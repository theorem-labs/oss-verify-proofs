(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk Arr Cells Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeSuffixAU BuildModeLoopStartAU BuildModeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Store := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeMemoryAU.
Module Loop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeLoopStartAU.
Module Suffix := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeSuffixAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
Section Count.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (ctx:actxA) (a mode rw lo sp:Z)
    (v:vmc) (payload:list byte) (m0:word->option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  #[local] Abbreviation state := (Store.state a mode lo sp v payload m0).
  #[local] Abbreviation ev m off r := (evtF segs R Q (MS r F (wz (AddrAUS.f_build_mode+off)) fc None m (seg_rom segs))).
  #[local] Abbreviation encode := (map (Z_to_bv 8)).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  Definition terminal m (n:Z) := forall u1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u18 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31:word,ev m 0x1a8 (mkR u1 (wz sp) x3 x4 u5 u6 u7 (wz rw) (wz mode) u10 u11 u12 u13 u14 u15 u16 u17 u18 (wz SHB) (wz (18446744073709551615-mode)) (wz n) u22 u23 u24 u25 u26 u27 u28 u29 u30 u31).

  Hypotheses (L:Store.layout a mode lo sp v payload) (image:image_range)
    (vr:rng R a VSIZE) (vs:rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)))
    (pr:rng R (mv_prog v) (mv_prog_len v)) (ps:rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))).
  Hypotheses (base:shbase_ok segs m0) (bottom:ATOP<=lo) (stk:rng R lo (sp-lo)).
  Hypotheses (ctx_ok:fpA ctx R) (globals:glob_shzSAU m0)
    (buffer_rng:rng R mode 16) (shadow_rng:rng R (shadow_of mode) 1)
    (zero:bytes_at segs m0 (shadow_of mode) [Z_to_bv 8 0]).

  Lemma run m b q pc pre rest :
    0<=b<=1 -> b=Z.of_nat (length pre) -> 0<=q<256 ->
    state pc (encode pre++rest) m ->
    (forall ex final trailing mx, build_mode_siteSU.bm_extrasU (mv_frame_end v) payload pc (Z.to_nat (q mod 7))=(ex,final) ->
       state final (encode (pre++ex)++trailing) mx -> terminal mx (Z.of_nat (length (pre++ex)))) ->
    ev m 0xc8 (Loop.initial x1 (wz sp) x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 mode rw a b q).
  Proof.
    intros bias idx amount active K.
    pose proof (Store.memory _ _ _ _ _ _ _ _ _ _ active) as inv.
    pose proof (Store.capacity _ _ _ _ _ _ _ _ _ _ active) as cap.
    pose proof (Store.input_area _ _ _ _ _ _ L) as va.
    pose proof (Store.buffer_area _ _ _ _ _ _ L) as ba.
    assert (dest:0<=mode<2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in ba;lia).
    assert (vm:0<=a<2^47) by (unfold amem_rng,SHB,HIGHMEM_LO,VSIZE in va;lia).
    assert (length_ok:0<=(q mod 7)<=6) by
      (first [exact amount|pose proof (Z.mod_pos_bound q 7 ltac:(lia));lia]).
    eapply Loop.choose;try eassumption.
    - intros none u w. rewrite none in K.
      specialize (K [] pc rest m eq_refl). rewrite app_nil_r in K. rewrite idx. apply (K active).
    - intros positive u w. eapply Loop.prepare;try eassumption;try lia.
      intros p t h.
      remember (Z.to_nat (q mod 7)) as rounds eqn:round_count;destruct rounds as [|fuel];[lia|].
      assert (fuel_size:Z.of_nat (S fuel)=(q mod 7)) by lia.
      pose proof (Suffix.walk R Q ctx a mode rw lo sp (b+(q mod 7)) v payload m0 F fc x3 x4 x5 x6 x7
        x16 x17 x28 x29 x30 x31 L image vr vs pr ps base bottom stk ctx_ok globals buffer_rng shadow_rng zero
        fuel pre rest pc m (Suffix.Scratch x1 p h t x13 x14 x15)) as walk.
      cbv zeta in walk. specialize (walk ltac:(lia) ltac:(lia) ltac:(lia) active).
      rewrite <-idx in walk. unfold Suffix.regs,Suffix.Extra.regs in walk. unfold Loop.ready.
      replace (b+(q mod 7)-b) with (q mod 7) in walk by lia.
      apply walk. intros ex final trailing mx temp result saved.
      pose proof (Store.cursor _ _ _ _ _ _ _ _ _ _ active) as bound.
      pose proof (SU_A35_proof.bm_extras35 (mv_frame_end v) payload pc (S fuel) (proj2 bound)) as shape.
      rewrite result in shape. cbn [fst snd] in shape.
      specialize (K ex final trailing mx result saved). unfold terminal in K.
      rewrite length_app,Nat2Z.inj_add,<-idx in K. replace (Z.of_nat (length ex)) with (q mod 7) in K by lia.
      destruct temp;apply K.
  Qed.
End Count.
