(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA RTlsA StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_armexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section SerRelA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_release_a AHEAPa.

   
  Local Ltac ser_brc v :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with v by (vm_compute; reflexivity)
    end.

   
  Lemma ser_rel_fakeA : forall (Q : machine_state -> Prop) (RNG : footprint) L st LB (m : word -> option byte)
      (SP0 F : Z) (hdr : word) (fv b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let FL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag L 2 F in
    0 < F -> F mod 64 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2) ->
    ATOP + 4096 <= SP0 - 160 -> SP0 <= 2^47 ->
    AddrAS.img_hi <= FL -> (FL + 1 <= F \/ F + 256 <= FL) -> (FL + 1 <= shadow_of F \/ shadow_of F + 32 <= FL) ->
    FL + 1 <= SP0 - 160 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 2) F
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2) :: LB) m ->
    rw_cells psegsAS m F [C8 hdr] ->
    rw_cells psegsAS m (F + 248) [C8 (Z_to_bv 64 FL)] ->
    rw_cells psegsAS m FL [C1 fv] ->
    rw_cells psegsAS m (shadow_of F) [C1 b0; C1 b1; C1 b2; C1 b3; C1 b4; C1 b5; C1 b6; C1 b7;
                                    C1 b8; C1 b9; C1 b10; C1 b11; C1 b12; C1 b13; C1 b14; C1 b15; C1 b16; C1 b17; C1 b18; C1 b19; C1 b20; C1 b21; C1 b22; C1 b23; C1 b24; C1 b25; C1 b26; C1 b27; C1 b28; C1 b29; C1 b30; C1 b31] ->
    rw_cells psegsAS m (SP0 + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    mem_inv psegsAS m ->
    rng RNG F 256 -> rng RNG (shadow_of F) 32 -> rng RNG FL 1 -> rng RNG (SP0 - 160) 160 ->
    (forall (m' : word -> option byte) (a1 : word),
       munch [(F, F + 8); (shadow_of F, shadow_of F + 32); (FL, FL + 1)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegsAS m' -> AHEAPa L RNG st LB m' ->
       Q (MS (mkR x1 (Z_to_bv 64 SP0) x3 x4 y5 y6 y7 x8 x9 y10 a1 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             FR (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 y2 x3 x4 y5 y6 y7 (Z_to_bv 64 SP0) y9 y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 F) y19 y20 y21 y22 y23 y24 y25 (Z_to_bv 64 (shadow_of F)) (Z_to_bv 64 F) y28 y29 y30 y31)
          FR (Z_to_bv 64 A_SER_REL) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG L st LB m SP0 F hdr fv b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
           x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 FR fc FL
           FP F64 ABK SPA SPH FLI FLF FLSH FLS HP HDR FLP FLC SHC SAV MI RF RSH RFL RSV K.
    unfold A_SER_REL, ser_saves in *.
     
    assert (SBR : AddrAS.img_hi <= shadow_of F /\ shadow_of F + 32 <= SP0 - 160 /\
                  (shadow_of F + 32 <= F \/ F + 256 <= shadow_of F) /\ AddrAS.img_hi <= F /\ F + 256 <= SP0 - 160).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize in ABK.
      change (2 ^ (6 + 2)) with 256 in ABK.
      unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - ABK FP SPA SPH AL AH. Z.div_mod_to_equations. lia. }
    assert (NZ : bv_eqb (Z_to_bv 64 F) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; lia. }
    remember (shadow_of F) as SHF eqn:HSHF.
    pose proof (munch_refl [(F, F + 8); (SHF, SHF + 32); (FL, FL + 1)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    zstep. zstep. zstep. zstep. rewrite NZ. zstep.
    replace (Z_to_bv 64 (-11)) with (Z_to_bv 64 18446744073709551605) by (apply Z_to_bv_eqm; reflexivity).
    do 32 zstep.
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    subst SHF.
    replace (SP0 + -160 + 160) with SP0 in * by lia.
    match goal with M : munch [(F, F + 8); _; (FL, FL + 1)] m ?mf |- _ =>
      rename M into Mfinal; set (mf0 := mf) in * end.
      assert (GRf : forall x, m x <> None -> mf0 x <> None).
      { intros x Hx; destruct (A_armexitA.outside_decA [(F, F + 8); (shadow_of F, shadow_of F + 32); (FL, FL + 1)]
                                 (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (Mfinal x O); exact Hx
        | cbn in IN; destruct IN as [E|[E|[E|[]]]]; injection E as <- <-;
          [ lazymatch goal with C : rw_cells psegsAS mf0 F _ |- _ =>
              eapply (A_armexitA.cells_someA mf0 F); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegsAS mf0 (shadow_of F) _ |- _ =>
              eapply (A_armexitA.cells_someA mf0 (shadow_of F)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegsAS mf0 FL _ |- _ =>
              eapply (A_armexitA.cells_someA mf0 FL); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end ] ]. }
      assert (FLV : mf0 (Z_to_bv 64 FL) = Some (Z_to_bv 8 0)).
      { lazymatch goal with C : rw_cells psegsAS mf0 FL [C1 ?v] |- _ =>
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ C) as (_ & _ & HB) end;
        specialize (HB 0%nat ltac:(cbn; lia)); cbn in HB; rewrite Z.add_0_r in HB;
        rewrite ref_mrd_overlay in HB by (rewrite Mem.wa_unsigned by lia; lia); exact HB. }
      eapply (K mf0); [exact Mfinal| exact GRf| assumption|].
      eapply FREL; [exact HP| | exact GRf| exact FLV].
      intros x Hx; apply Mfinal; cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize in Hx;
      change (2 ^ (6 + 2)) with 256 in Hx; change (256 / 8) with 32 in Hx; fold FL in Hx;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hx; repeat split; try exact I; lia.
  Qed.

   
  Lemma ser_rel_realA : forall (Q : machine_state -> Prop) (RNG : footprint) L st LB (m : word -> option byte)
      (SP0 L0 : Z) (hdr : word) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    ATOP + 4096 <= L0 -> L0 mod 32 = 0 -> L0 + 192 <= SP0 - 160 -> SP0 <= 2^47 ->
    AHEAPa L RNG st LB m ->
    rw_cells psegsAS m L0 [C8 hdr] ->
    rw_cells psegsAS m (shadow_of L0) [C1 b0; C1 b1; C1 b2; C1 b3; C1 b4; C1 b5; C1 b6; C1 b7; C1 b8; C1 b9; C1 b10; C1 b11; C1 b12; C1 b13; C1 b14; C1 b15; C1 b16; C1 b17; C1 b18; C1 b19; C1 b20; C1 b21; C1 b22; C1 b23] ->
    rw_cells psegsAS m (SP0 + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    mem_inv psegsAS m ->
    rng RNG L0 8 -> rng RNG (shadow_of L0) 24 -> rng RNG (SP0 - 160) 160 ->
    (forall (m' : word -> option byte) (a1 : word),
       munch [(L0, L0 + 8); (shadow_of L0, shadow_of L0 + 24)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegsAS m' -> AHEAPa L RNG st LB m' ->
       rw_cells psegsAS m' (shadow_of L0) (repeat (C1 (Z_to_bv 8 0)) 24) ->
       Q (MS (mkR x1 (Z_to_bv 64 SP0) x3 x4 y5 y6 y7 x8 x9 y10 a1 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             FR (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 y2 x3 x4 y5 y6 y7 (Z_to_bv 64 SP0) y9 y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 0) y19 y20 y21 y22 y23 y24 y25 (Z_to_bv 64 (shadow_of L0)) (Z_to_bv 64 L0) y28 y29 y30 y31)
          FR (Z_to_bv 64 A_SER_REL) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG L st LB m SP0 L0 hdr b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23
           x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 FR fc
           LA L32 LS SPH HP HDR SHC SAV MI RL RSH RSV K.
    unfold A_SER_REL, ser_saves in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (SBR : AddrAS.img_hi <= shadow_of L0 /\ shadow_of L0 + 24 <= L0 /\
                  8 * (shadow_of L0 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF) = L0).
    { unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. clear - LA L32 LS SPH AL AH. Z.div_mod_to_equations. lia. }
    remember (shadow_of L0) as SHL eqn:HSHL.
    pose proof (munch_refl [(L0, L0 + 8); (SHL, SHL + 24)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    zstep. zstep. zstep. zstep. ser_brc true.
    do 24 zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    replace (SP0 + -160 + 160) with SP0 in * by lia.
    destruct SBR as (SB1 & SB2 & SB3).
     
    assert (HA' : AHEAPa L RNG st LB m0).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m0
                [(L0, L0 + 8); (SHL, SHL + 24)] HP MU WM _).
      constructor; [|constructor; [|constructor]]; cbn [fst snd].
      - left. left. split; lia.
      - right. right. left. try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in *. split; lia. }
    assert (GRf : forall x, m x <> None -> m0 x <> None).
    { intros x Hx. destruct (A_armexitA.outside_decA [(L0, L0 + 8); (SHL, SHL + 24)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - rewrite (MU x O); exact Hx.
      - cbn in IN; destruct IN as [E|[E|[]]]; injection E as <- <-.
        + eapply (A_armexitA.cells_someA m0 L0); [exact HDR| lia| cbn [cells_size csize Nat.add]; lia].
        + eapply (A_armexitA.cells_someA m0 SHL); [exact SHC| lia| cbn [cells_size csize Nat.add]; lia]. }
    subst SHL.
    eapply K; [exact MU| exact GRf| exact MI| exact HA'| cbn [repeat]; exact SHC].
  Qed.
End SerRelA.
