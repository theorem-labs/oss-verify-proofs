(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Arr Cells Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BuildModeInputA BuildModeMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Store := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BuildModeMemoryA.
Module Machine := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BuildModeInputA.
Module Input := BuildModeModel.Input.
#[local] Abbreviation wz := (Z_to_bv 64).

Section Read.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (a mode lo sp:Z) (v:vmc) (payload:list byte) (m0:word->option byte).
  Variables (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x7 x8 x9 x11 x12 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31:word.
  #[local] Abbreviation regs := (Machine.regs x1 x2 x3 x4 x8 x9 x11 x12 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31 a).
  #[local] Abbreviation result := (Machine.result x1 x2 x3 x4 x7 x8 x9 x11 x12 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31 a).
  #[local] Abbreviation state := (Store.state a mode lo sp v payload m0).
  #[local] Abbreviation ev m off r := (evtF psegsAS R Q (MS r F (wz (AddrAS.f_build_mode+off)) fc None m (seg_rom psegsAS))).

  Lemma take s pc bytes m tmp :
    Store.layout a mode lo sp v payload -> state pc bytes m ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rng R a VSIZE -> rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)) ->
    rng R (mv_prog v) (mv_prog_len v) -> rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall b q m' t1 t2,Input.obyte (mv_frame_end v) payload pc=(b,q) ->
      state q bytes m' -> ev m' (Machine.finish s) (result s (mv_frame_end v) (b mod Machine.modulus s) t1 t2)) ->
    ev m (Machine.start s) (regs s (wz pc) x7 (wz (mv_frame_end v)) tmp).
  Proof.
    intros L active image area shadow source zone K.
    pose proof active as [bound length vm inv data clear protected stack buf old wm].
    pose proof L as [pre va pa ba ca positive al dv dp ds vs room ai bi si cut].
    pose proof (BuildModeModel.cursor_pre a v payload pc pre bound) as input.
    eapply (Machine.read R Q F fc x1 x2 x3 x4 x7 x8 x9 x11 x12 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31 a m s (set_pc v pc) payload tmp);
      try eassumption.
    intros m' t1 t2 current memory program clear' protect' changes mono.
    pose proof (BuildModeModel.cursor_read v payload pc) as (value & cursor).
    pose proof (Input.obyte_range (mv_frame_end v) payload pc (proj2 bound)) as bounds.
    destruct (Input.obyte (mv_frame_end v) payload pc) as [b q] eqn:E. cbn [fst snd] in *.
    rewrite value,cursor in *. apply K with (q:=q);[reflexivity|].
    eapply Store.after_read;try eassumption;try tauto.
    - eapply stk_transport_disjoint;[exact stack|exact changes|exact mono|]. cbn [disjoint_from]. unfold VSIZE in *;intuition lia.
    - eapply munch_weaken;[|exact changes]. unfold sub_fp,Store.input_writes;cbn [outside];tauto.
  Qed.
End Read.
