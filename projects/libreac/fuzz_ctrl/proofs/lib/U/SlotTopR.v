From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.libreac.fuzz_ctrl Require Statements.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib Require Import
  U.Reusable.YK11 U.Reusable.YM05 U.Reusable.YM02 A.Reusable.YO0i U.Reusable.YO0d U.Reusable.YO05 U.Reusable.YO06 U.Reusable.YO09 U.Reusable.YH00 U.Reusable.YH02 U.Reusable.YI5b U.Reusable.YI5c U.Reusable.YL0g U.Reusable.YL0i U.Reusable.YL0k U.Reusable.YL0s.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.U Require Import ZTraceSpec ZComplete ZAllocator Img0.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.U.Reusable.R Require Import Cfg.
Import ListNotations.
Open Scope Z_scope.
Definition zlib_contract_R (LS : lib_shape) (RI : list byte -> nat -> list (Z * Z) -> astate -> Prop) (G R : list (Z * Z))
    (GI : nat -> list (Z * Z) -> (word -> option byte) -> Prop) (f : list byte -> list byte) : Prop :=
  forall rc : RunCeil, @lib_contract_x_R_all AcfgMode rc LS src0_msyms (@zlib_API rc)
    src0_sink_head src0_sink RI G R GI f LIBPC RA_LIB EMPTY LIB_STACK.
Theorem plain_halts_from_slot_R : forall (LS : lib_shape) (RI : list byte -> nat -> list (Z * Z) -> astate -> Prop) G R GI f,
  shape_permitted LS ->
  (forall data, leaves (fun r => match fst r with DL_run _ _ _ => RI (payload data) 0%nat [] (snd r) | _ => True end)
     (driver_tree data)) ->
  (forall a, in_globals G a -> in_globals src0_G a) ->
  (forall a, in_globals R a -> in_globals src0_R a) ->
  G_local_T src0segs G GI ->
  (forall mem, G_img src0segs G mem -> GI 0%nat [] mem) ->
  zlib_contract_R LS RI G R GI f -> Statements.ubsan_halts.
Proof.
  intros LS RI G R GI f HLSP HDRV HG HRR GIL GI0 H.
  apply (plain_halts_from_runtime_contracts_R LS RI G R GI f HLSP HDRV HG HRR GIL GI0).
  intros rc. exists (@zlib_API rc). split; [apply zlib_allocator_extra | apply H].
Qed.
