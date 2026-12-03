(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Arr Cells Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Store := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeMemoryAU.
Module Input := BuildModeModel.Input.
#[local] Abbreviation wz := (Z_to_bv 64).

Section Read.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (a mode lo sp:Z) (v:vmc) (payload:list byte) (m0:word->option byte).
  Variables (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  #[local] Abbreviation regs ra ret b c d e f := (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 ret b c d e f x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  #[local] Abbreviation state := (Store.state a mode lo sp v payload m0).
  #[local] Abbreviation ev m p r := (evtF psegsAUS R Q (MS r F p fc None m (seg_rom psegsAUS))).

  Lemma take pc bytes m :
    Store.layout a mode lo sp v payload -> shbase_ok psegsAUS m0 -> state pc bytes m -> ATOP<=lo ->
    rng R lo (sp-lo) -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    rng R a VSIZE -> rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)) ->
    rng R (mv_prog v) (mv_prog_len v) -> rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall b q m' ra t1 t2 t3 t4 t5,Input.obyte (mv_frame_end v) payload pc=(b,q) ->
      state q bytes m' -> ev m' (ret_pc x1) (regs ra (wz b) t1 t2 t3 t4 t5)) ->
    ev m (wz AddrAUS.f_dsl_u8) (regs x1 (wz a) x11 x12 x13 x14 x15).
  Proof.
    intros L base active high stack_rng image area shadow source zone K.
    pose proof (Store.shadow_base _ _ _ _ _ _ _ _ _ _ L base active) as sh.
    pose proof active as [bound length vm inv data clear protected stack buf old wm].
    pose proof L as [pre va pa ba ca positive al dv dp ds vs room ai bi si cut].
    pose proof (BuildModeModel.cursor_pre a v payload pc pre bound) as input.
    eapply evtF_cut.
    - eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R sp a (set_pc v pc) payload lo);
        try eassumption;cbn;unfold VSIZE in *;lia.
    - intros ms (ra & t1 & t2 & t3 & t4 & t5 & m' & -> & changes & mono & memory & current & program & stk' & base' & clear' & protect').
      pose proof (BuildModeModel.cursor_read v payload pc) as (value & cursor).
      pose proof (Input.obyte_range (mv_frame_end v) payload pc (proj2 bound)) as bounds.
      destruct (Input.obyte (mv_frame_end v) payload pc) as [b q] eqn:E. cbn [fst snd] in *.
      rewrite value,cursor in *. apply K with (q:=q);[reflexivity|].
      eapply Store.after_read;try eassumption;tauto.
  Qed.
End Read.
