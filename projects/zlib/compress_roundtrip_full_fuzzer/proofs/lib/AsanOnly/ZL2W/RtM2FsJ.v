(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FsJ — RtM2FsA's three fake-stack contracts at J (g-residue,           ; R1 option 2,             ; my
      statement layer).  NEW.  STATEMENTS ONLY.
    rta_fsm_spec / rta_fsfree_spec / rta_shclr_spec word for word, with       's GzCallJ.call_contractJ in place of
    call_contract (the call's ghost Σ linked at the pre by [gl]; gz_postJ at the post). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.GzCallJ.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section FsJ.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
Variable fsstk : Z.
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Variable gl : rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Local Notation call := (call_contractJ step nexit silent MR RT env frame gl).

Definition rta_fsm_specJ : Prop :=
  forall (c0 : Cl) (O : list (ptr * Z)) (A n FF0 : Z) (m0 : mem),
  call rta_fsm_pc fsstk O (mret tt) ([(FF0 + 24, FF0 + 32); (shad FF0, shad FF0 + rta_ff_sh)] ++ ffcells c0 FF0) []
    (fun _ => O)
    (fun c s m sp a0 _ _ _ _ _ _ _ => c = c0 /\ a0 = wz rta_ff_size /\ client c s sp A n
       /\ m = m0 /\ ffresh c s m FF0 /\ (A + n <= FF0 \/ FF0 + rta_ff_size <= A)
       /\ (A + n <= shad FF0 \/ shad FF0 + rta_ff_sh <= A))
    (fun _ s' m' a0' => exists FF : Z, a0' = wz FF /\ 0 <= FF < 2 ^ 64
       /\ ((FF = 0 /\ keeps psegs ([(FF0 + 24, FF0 + 32); (shad FF0, shad FF0 + rta_ff_sh)] ++ ffcells c0 FF0) m0 m'
            /\ (forall s1 m1, ffrel s1 m1))
           \/ (0 < FF /\ FF + rta_ff_size <= 2 ^ 64 /\ FF mod 32 = 0 /\ ffr c0 s' FF
               /\ (exists jf : list byte, rw_cells psegs m' FF [CB 1568 jf])
               /\ (exists jsh : list byte, rw_cells psegs m' (shad FF) [CB 196 jsh])
               /\ FF = FF0
               /\ (A + n <= FF \/ FF + rta_ff_size <= A)
               /\ (A + n <= shad FF \/ shad FF + rta_ff_sh <= A)
               /\ (FF + rta_ff_size <= rta_img_lo \/ rta_img_hi <= FF)
               /\ (FF + rta_ff_size <= shad 0 \/ shad UTOP <= FF)
               /\ ffheld c0 s' m' FF))).

Definition rta_fsfree_specJ : Prop :=
  forall (c0 : Cl) (O : list (ptr * Z)) (FF : Z),
  call rta_fsfree_pc fsstk O (mret tt) ([(shad FF, shad FF + rta_ff_sh)] ++ ffcells c0 FF) [] (fun _ => O)
    (fun c s m _ a0 a1 _ _ _ _ _ _ => c = c0 /\ a0 = wz FF /\ a1 = wz rta_ff_size /\ ffr c s FF /\ ffheld c s m FF)
    (fun _ s' m' _ => ffrel s' m').

Definition rta_shclr_specJ : Prop :=
  forall (O : list (ptr * Z)) (A : Z),
  call rta_shclr_pc fsstk O (mret tt) [(A, A + rta_ff_sh)] [] (fun _ => O)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz rta_ff_sh /\ 0 <= A /\ A + rta_ff_sh <= 2 ^ 64 /\ shad 0 <= A
       /\ A = shad (bv_unsigned sp) /\ bv_unsigned sp mod 8 = 0 /\ client c s sp (bv_unsigned sp) rta_ff_size
       /\ exists j : list byte, rw_cells psegs m A [CB 196 j])
    (fun _ _ m' _ => rw_cells psegs m' A [CB 196 (repeat z8 196)]).

End FsJ.
