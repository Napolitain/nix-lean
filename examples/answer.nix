let
  add = x: y: x + y;
  result = add 20 22;
  show =
    {
      value,
      label ? "answer",
      ...
    }:
    {
      ${label} = value;
    };
in
show {
  value = result;
  ignored = throw "unused";
}
