(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a Callee6a CalleeSF6a FrameA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition RETIRED_MAGIC : Z := 1172321806.

Lemma outside_decA : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & IN & R)].
  - destruct (Z.lt_ge_cases x lo); [left; split; [lia| exact O]|].
    destruct (Z.lt_ge_cases x hi); [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
  - right. exists l, h. split; [right; exact IN| exact R].
Qed.

Lemma rw_cells_agreeA : forall (m m' : word -> option byte) A cs, rw_cells psegsAS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegsAS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))) by (apply EQ; lia).
    specialize (WW i Hi). unfold wview in *. rewrite E. exact WW.
Qed.

Lemma cells_someA : forall (m : word -> option byte) A cs, rw_cells psegsAS m A cs -> AddrAS.img_hi <= A ->
  forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m x <> None.
Proof.
  intros m A cs [[Hwf (H0 & H1 & HB)] _] HA x Hx. pose proof (cells_bytes_length cs Hwf) as CL.
  pose proof (bv_unsigned_in_range 64 x) as XR.
  set (i := Z.to_nat (bv_unsigned x - A)).
  assert (Hi : (i < length (cells_bytes cs))%nat) by (subst i; rewrite CL; lia).
  pose proof (HB i Hi) as E.
  assert (Ex : Mem.wa (A + Z.of_nat i) = x).
  { apply bv_eq. rewrite Mem.wa_unsigned by (subst i; lia). subst i. rewrite Z2Nat.id by lia. lia. }
  rewrite Ex in E. rewrite ref_mrd_overlay in E by lia.
  destruct (nth_error (cells_bytes cs) i) eqn:EN; [| apply nth_error_None in EN; lia].
  rewrite E. discriminate.
Qed.



Section TrEPI.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.rt_real_memset m.
  Hypothesis SETSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeSF6a.set_shadow_run6aF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.A6A_SETSHF5 245.

  Lemma SA_tr_EPI : forall (Q : machine_state -> Prop) (RNG : footprint) L st LB (m : word -> option byte)
      (SPF FB VA : Z) (h0 h1 h2 rcw : word) (fv : byte) (lo mid : list byte)
      (r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 : word)
      (y1 x3 x4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let FL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag L 4 FB in
    AddrAS.img_hi <= FB -> FB mod 64 = 0 -> FB + 1024 <= SPF - 224 ->
    (shadow_of FB + 128 <= FB \/ FB + 1024 <= shadow_of FB) -> AddrAS.img_hi <= shadow_of FB -> shadow_of FB + 128 <= SPF - 224 ->
    AddrAS.img_hi <= FL -> FL + 1 <= SPF - 224 -> (FL + 1 <= FB \/ FB + 1024 <= FL) ->
    (FL + 1 <= shadow_of FB \/ shadow_of FB + 128 <= FL) -> SPF <= 2 ^ 47 -> SPF mod 32 = 0 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 4) FB
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4) :: LB) m ->
    rw_cells psegsAS m FB [C8 h0; C8 h1; C8 h2] ->
    rw_cells psegsAS m (FB + 1016) [C8 (Z_to_bv 64 FL)] ->
    rw_cells psegsAS m FL [C1 fv] ->
    rw_cells psegsAS m (SPF + -224)
      (CB 88 lo :: C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid
       :: [C8 r27; C8 r26; C8 r25; C8 r24; C8 r23; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1]) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (shadow_of FB) 128 ->
    mem_inv psegsAS m ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG FB 1024 -> rng RNG (shadow_of FB) 128 -> rng RNG FL 1 ->
    rng RNG (SPF - 224) 224 ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(FB, FB + 8); (shadow_of FB, shadow_of FB + 128); (FL, FL + 1)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegsAS m' -> AHEAPa L RNG st LB m' ->
       Q (MS (mkR r1 (Z_to_bv 64 SPF) x3 x4 t0 t1 t2 r8 r9 rcw a1 a2 a3 a4 a5 a6 a7
                  r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 t3 t4 t5 t6)
             FR (ret_pc r1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (SPF + -224)) x3 x4 y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -224)) y10 y11 y12 y13
               y14 y15 y16 y17 (Z_to_bv 64 FB) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 VA) rcw y22 y23 y24 y25 y26 y27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 SA_DEPI) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG L st LB m SPF FB VA h0 h1 h2 rcw fv lo mid r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27
           y1 x3 x4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc FL
           F0 F64 FBL SHS SH0 SHL FLI FLB FLF FLS SP47 SP32 HP HDR TAIL FLC SAV MAPS MI RIMG RFR RFS RFL RSF K.
    unfold SA_DEPI in *.
    pose proof (RTMS _ _ _ _ _ HP) as RTM.
    remember (shadow_of FB) as SHF eqn:HSHF.
    pose proof (munch_refl [(FB, FB + 8)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    zstep. zstep. zstep. zstep. zstep. brF_f Br. try clear Br. zstep. zstep. zstep.
     
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (GRk : forall x, m x <> None -> mk x <> None);
      [ intros x Hx; destruct (outside_decA [(FB, FB + 8)] (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (MU x O); exact Hx
        | cbn in IN; destruct IN as [E|[]]; injection E as <- <-;
          eapply (cells_someA mk FB); [eassumption| exact F0| cbn [cells_size csize Nat.add]; lia] ] |];
      assert (MAPk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mk SHF 128)
        by (intros x Hx; apply GRk; apply MAPS; exact Hx);
      assert (RTMk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.rt_real_memset mk);
      [ destruct RTM as [C1 C2]; split;
        (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.cell_keep; [eassumption| lia| lia|];
         intros x Hx; split;
         [ unfold mrd; rewrite (MU (Mem.wa x)); [reflexivity|];
           rewrite Mem.wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia
         | intros W0; apply WM; exact W0 ]) |]
    end.
    eapply evtF_cut.
    { eapply (SETSH RNG
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ SHF 128);
        rewrite ?unsigned_lit by lia;
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
      all: first [ assumption | reflexivity | lia ]. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FIL3 & SO3 & GR3 & MI3).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs) with (seg_rom psegsAS).
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in MI3.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
     
    lazymatch goal with M : munch _ m ?mk |- _ =>
      assert (MU3 : munch [(FB, FB + 8); (SHF, SHF + 128); (FL, FL + 1)] m m3);
      [ intros x Hx; cbn [outside] in Hx; destruct Hx as (H1 & H2 & H3 & _);
        rewrite (SO3 x) by lia; apply M; cbn [outside]; repeat split; try exact I; lia |];
      assert (WM3 : wmono psegsAS m m3) by (intros x Hx; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.wmono_grow psegsAS _ _ GR3); apply WM; exact Hx);
      assert (GR3' : forall x, m x <> None -> m3 x <> None) by (intros x H; apply GR3; apply GRk; exact H);
      assert (TAIL3 : rw_cells psegsAS m3 (FB + 1016) [C8 (Z_to_bv 64 FL)]);
      [ eapply rw_cells_agreeA; [eassumption|]; intros a Ha; cbn [cells_size csize Nat.add] in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |];
      assert (SAV3 : rw_cells psegsAS m3 (SPF + -224)
                       (CB 88 lo :: C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid
                        :: [C8 r27; C8 r26; C8 r25; C8 r24; C8 r23; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1]));
      [ eapply rw_cells_agreeA; [eassumption|]; intros a Ha;
        change (Z.of_nat (cells_size (CB 88 lo :: C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid
                  :: [C8 r27; C8 r26; C8 r25; C8 r24; C8 r23; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1])))
          with 224 in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |];
      assert (FLC3 : rw_cells psegsAS m3 FL [C1 fv]);
      [ eapply rw_cells_agreeA; [exact FLC|]; intros a Ha; cbn [cells_size csize Nat.add] in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |]
    end.
     
    clear MU WM TAIL SAV FLC HDR.
    change (id (munch [(FB, FB + 8); (SHF, SHF + 128); (FL, FL + 1)] m m3)) in MU3.
    change (id (wmono psegsAS m m3)) in WM3.
    pose proof (munch_refl [(FL, FL + 1)] m3) as MU. pose proof (wmono_refl psegsAS m3) as WM.
     
    zstep. zstep. zstep.
     
    zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep.
    apply evtF_done.
    unfold id in MU3, WM3.
    subst SHF.
    lazymatch goal with M : munch [(FL, FL + 1)] m3 ?mf |- _ =>
      assert (MUf : munch [(FB, FB + 8); (shadow_of FB, shadow_of FB + 128); (FL, FL + 1)] m mf);
      [ intros x Hx; pose proof Hx as Hx'; cbn [outside] in Hx'; destruct Hx' as (_ & _ & H3 & _);
        rewrite (M x) by (cbn [outside]; split; [exact H3| exact I]); apply MU3; exact Hx |];
      assert (GRf : forall x, m x <> None -> mf x <> None);
      [ intros x Hx; destruct (outside_decA [(FL, FL + 1)] (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (M x O); apply GR3'; exact Hx
        | cbn in IN; destruct IN as [E|[]]; injection E as <- <-;
          eapply (cells_someA mf FL); [eassumption| exact FLI| cbn [cells_size csize Nat.add]; lia] ] |];
      assert (FLV : mf (Z_to_bv 64 FL) = Some (Z_to_bv 8 0));
      [ lazymatch goal with C : rw_cells psegsAS mf FL [C1 ?v] |- _ =>
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ C) as (_ & _ & HB) end;
        specialize (HB 0%nat ltac:(cbn; lia)); cbn in HB; rewrite Z.add_0_r in HB;
        rewrite ref_mrd_overlay in HB by (rewrite Mem.wa_unsigned by lia; lia); exact HB |];
      eapply (K mf); [exact MUf| exact GRf| assumption|];
      eapply FREL; [exact HP| | exact GRf| exact FLV];
      intros x Hx; apply MUf; cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize in Hx;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hx; repeat split; try exact I; lia
    end.
  Qed.
End TrEPI.
