From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
Class NativeRunImage := {
  nri_input : ProcInput;
  nri_sp : word;
  nri_mbase : word
}.
Definition native_run_image inp sp mbase : NativeRunImage :=
{| nri_input := inp; nri_sp := sp; nri_mbase := mbase |}.
