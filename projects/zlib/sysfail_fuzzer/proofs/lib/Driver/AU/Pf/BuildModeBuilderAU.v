(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk Arr Cells Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeCountAU BuildModeBaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Count := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeCountAU.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeBaseAU.
Module Store := Count.Store.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation base_byte j := (Prelim.znth ZArmsD.GZ_BASE j).
Definition prefix j := if base_byte j =? 0 then [] else [base_byte j].
Lemma skip_base j : 0<=j<5 -> (base_byte j =? 0)=(j=?3).
Proof.
  intros bound. assert (j=0 \/ j=1 \/ j=2 \/ j=3 \/ j=4) as H by lia;destruct H as [H|[H|[H|[H|H]]]];subst j;reflexivity.
Qed.
Section Builder.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (ctx:actxA) (a mode rw lo sp:Z)
    (v:vmc) (payload:list byte) (m0:word->option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  #[local] Abbreviation state := (Store.state a mode lo sp v payload m0).
  #[local] Abbreviation ev m off r := (evtF segs R Q (MS r F (wz (AddrAUS.f_build_mode+off)) fc None m (seg_rom segs))).
  #[local] Abbreviation encode := (map (Z_to_bv 8)).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  Definition entry j q := Base.regs x1 (wz sp) x3 x4 x5 x6 x7 x14 x15 x16 x17 (wz a)
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 mode rw q j x11 x12 x13 x21.
  #[local] Abbreviation terminal := (Count.terminal R Q mode rw sp F fc x3 x4).

  Hypotheses (L:Store.layout a mode lo sp v payload) (image:image_range)
    (vr:rng R a VSIZE) (vs:rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)))
    (pr:rng R (mv_prog v) (mv_prog_len v)) (ps:rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))).
  Hypotheses (base:shbase_ok segs m0) (bottom:ATOP<=lo) (stk:rng R lo (sp-lo)).
  Hypotheses (ctx_ok:fpA ctx R) (globals:glob_shzSAU m0)
    (buffer_rng:rng R mode 16) (shadow_rng:rng R (shadow_of mode) 1)
    (zero:bytes_at segs m0 (shadow_of mode) [Z_to_bv 8 0]).

  Lemma run m pc bytes j q :
    0<=j<5 -> 0<=q<256 -> state pc bytes m ->
    (forall ex final trailing mx, build_mode_siteSU.bm_extrasU (mv_frame_end v) payload pc (Z.to_nat (q mod 7))=(ex,final) ->
       state final (encode (prefix j++ex)++trailing) mx -> terminal mx (Z.of_nat (length (prefix j++ex)))) ->
    ev m 0x78 (entry j q).
  Proof.
    intros choice amount active K.
    destruct bytes as [|old tail];[pose proof (Store.capacity _ _ _ _ _ _ _ _ _ _ active);discriminate|].
    pose proof (Store.buffer_area _ _ _ _ _ _ L) as area.
    assert (dest:0<=mode<2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in area;lia).
    assert (dst:rng R mode 1) by (eapply rng_sub;[exact buffer_rng|lia|lia]).
    pose proof (Store.globals _ _ _ _ _ _ _ _ _ _ L globals active) as tab.
    pose proof (Store.buffer_shadow _ _ _ _ _ _ _ R _ _ _ 0 L active ltac:(lia) shadow_rng zero) as (_ & clear).
    rewrite Z.add_0_r in clear.
    unfold entry. eapply Base.run with (ctx:=ctx) (old:=old) (tail:=tail);try eassumption.
    - exact (Store.memory _ _ _ _ _ _ _ _ _ _ active).
    - exact (Store.buffer _ _ _ _ _ _ _ _ _ _ active).
    - intros m' u w k bytes' writes mono inv.
      assert (change:munch [(mode+0,mode+0+1)] m m') by (rewrite Z.add_0_r;exact writes).
      pose proof (Store.after_write _ _ _ _ _ _ _ pc [] old tail
        (if j=?3 then old else Z_to_bv 8 (base_byte j)) m m' 0 L active eq_refl ltac:(lia) bytes' inv change mono) as saved.
      unfold prefix in K. rewrite (skip_base j choice) in K.
      split;intros chosen;[assert (bit:(j=?3)=true) by (apply Z.eqb_eq;assumption)|
                            assert (bit:(j=?3)=false) by (apply Z.eqb_neq;assumption)];
        rewrite bit in saved,K;cbn [app] in saved.
      all: pose proof (Count.run R Q ctx a mode rw lo sp v payload m0 F fc x1 x3 x4 x5 x6 x7 u w k x14 x15 x16 x17
         (wz j) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 L image vr vs pr ps base bottom stk ctx_ok globals buffer_rng shadow_rng zero m') as C.
      + exact (C 0 q pc [] (old::tail) ltac:(lia) eq_refl amount saved K).
      + exact (C 1 q pc [base_byte j] tail ltac:(lia) eq_refl amount saved K).
  Qed.
End Builder.
