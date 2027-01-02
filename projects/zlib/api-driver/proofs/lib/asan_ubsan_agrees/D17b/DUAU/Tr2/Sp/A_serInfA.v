(*                         (                   ;             mapping U_serinfT -> A_serInfA;                     ): the K_INF
   composition. Tree path D17b/DUAU/Tr2/Sp/A_serInfA.v. DRAFT: statements first (   ).
   - ki_body_stmt: the K_INF BODY, f_dsl_serialize + 0x148 (ser_dispA's kind-4 exit, the frame as ser_setupA leaves it)
     -> + 0x540 (ser_relA's entry), composing A_serKhdA.ki_hdA,              's A_serZsA.zs_iA, A_serinfW.ki_mkA / ki_gdA,
     A_serKhdA.ki_jnA. Base memory m (at + 0x148) for kinvA / kobjA / kstrA / the field cells; LB1 = FKBo 1 F0 :: LB;
     ser_win's cells come from SerWinA.ser_win_freeA (no premise). The stream grows by the head (zs_hd_outA 73 ..), the
     mark's long, the window (DslZlib.ser_window (rcv, d)). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serU32A A_serKeptA A_serCallA A_serEntA A_serZsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.   (* le1_Z: the join's byte store *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKhdA A_serKkitA A_serinfW A_serKglueA SerWinA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section KinfBody.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  Definition ki_body_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z))
      (S SP F0 lo W1 pv n tin tout adl dt mp mk rcv : Z) (d : list Z) (str slack : list byte) (s : list Z)
      (w0 w1 w2 FLW : word) (jk : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x23 x24 x28 x29 x30 x31 : word),
      let LB1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) F0
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LB in
      kgeoA L RNG LB LB1 WT S SP F0 lo W1 ->
      (* the memory at + 0x148 *)
      A_serCallA.ser_memA AI L RNG ast LB1 S SP lo W1 m -> A_serU32A.scellsA m S s ->
      rw_cells psegs m F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1;
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 96 jk;
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW] ->
      rw_cells psegs m (shadow_of F0) A_serEntA.ser_shpat ->
      (* ZS_I's object, fields and string, at m *)
      kobjA AI L RNG ast LB LB1 WT SP F0 pv 112 m ->
      rw_cells psegs m (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tin)] ->
      rw_cells psegs m (pv + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tout)] ->
      rw_cells psegs m (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz mp)] ->
      rw_cells psegs m (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz dt)] ->
      rw_cells psegs m (pv + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz adl)] ->
      0 <= n < 2^64 -> 0 <= tin < 2^64 -> 0 <= tout < 2^64 -> 0 <= adl < 2^64 -> -2^31 <= dt < 2^31 ->
      kstrA AI L RNG ast LB LB1 WT SP lo m mp str slack ->
      (* the tail's *)
      (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x ->
         outside [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
                  (F0 + 112, F0 + 116); (lo, SP)] x) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> -2^63 <= mk < 2^63 -> -2^31 <= rcv < 2^31 ->
      shz psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768 ->
      (forall x, shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win <= x
                 < shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + Z.of_nat (nshz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768) + 1 ->
         A_serKeptA.ser_keptA LB WT x) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win)
        (Z.of_nat (nshz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win)) ->
      kw_getPA AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateMark mk RNG L ast LB LB1 WT m S SP lo W1 F0 pv F x3 x8 x23 x24 ->
      (forall x22 : word,
         kw_gdPA AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateGetDictionary rcv d RNG L ast LB LB1 WT m S SP lo W1 F0 pv F x3 x8 x22 x23 x24
           (-8) (-8) (-8) (-8) (-8) 4) ->
      (forall (m' : mem) (fc' : bv 32) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z22 z28 z29 z30 z31 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
         kinvA AI L RNG ast LB LB1 WT S SP F0 lo W1 FLW (-8) (-8) (-8) (-8) (-8) (-8) m m'
           (s ++ A_serZsA.zs_hd_outA 73 n tin tout adl dt (if mp =? 0 then None else Some (map bv_unsigned str))
              ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_i64 mk
              ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_window (rcv, d)) ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (wz SP) x3 (wz RATP_A) z5 z6 z7 x8 (wz SP) (wz 0) z11 z12 z13 z14 z15 z16 z17
                 (wz F0) (wz S) (wz pv) (wz (F0 + 112)) z22 x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) z28 z29 z30 z31)
              F (wz A_SKH_REL) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SP) x3 (wz RATP_A) x5 x6 x7 x8 (wz SP) (wz 4) x11 x12 x13 x14 x15 x16 x17
              (wz F0) (wz S) (wz pv) (wz 4) (wz n) x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) x28 x29 x30 x31)
           F (wz A_SKH_K4) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** the K_INF body. KI_HEAD (+ 0x148 .. + 0x158) and the join (+ 0x510 .. + 0x51c) are walked inline (the same steps as
      A_serKhdA.ki_hdA / ki_jnA): those lemmas hand on the frame's munch, not its other cells, which kinvA needs *)
  Lemma ki_bodyA : ki_body_stmt.
  Proof.
    unfold ki_body_stmt. intros until x31. intros GEO CM SC FR SHP OBJ Ctin Ctout Cmp Cdt Cadl Rn Rtin Rtout Radl Rdt STR OGD
      FC0 RMK RCV WZ0 WZK RW RWS GMK GDX K.
    pose proof GEO as GEO0.
    pose proof (kframe_ofA m F0 w0 w1 w2 FLW jk FR SHP) as KF. clear FR SHP.
    destruct GEO as (G & WB & INF & F0P & F64 & SPS & INC & OWNK & SUBW & CALK & STRK).
    pose proof G as (S8 & SH & S47 & SPS1 & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (kd_factsA AI RNG L ast _ S SP F0 lo W1 m G ltac:(lia) INF F0P F64 SPS CM) as (FLO & SBR & RFB & RSF & OWNF & REALO).
    pose proof CM as (_ & MI & _).
    destruct KF as ((hd & HDR) & (t32 & T32) & (t48 & T48) & (d64 & D64) & (d80 & D80) & (d96 & D96) & (d112 & D112) & TAIL & SHC).
    unfold kshpA in SHC. cbn [map] in SHC.
    unfold A_serU32A.scellsA in SC.
    unfold kownW in OWNF, OWNK.
    remember (shadow_of F0) as SHF eqn:HSHF in *.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof (A_serKeptA.ser_keep_refl LB WT m) as KP0.
    (* the base memory's field cells, out of the store kit's reach (the 11-15 `id` idiom) *)
    assert (Ctin' : id (rw_cells psegs m (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tin)])) by exact Ctin. clear Ctin.
    assert (Ctout' : id (rw_cells psegs m (pv + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tout)])) by exact Ctout. clear Ctout.
    assert (Cmp' : id (rw_cells psegs m (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz mp)])) by exact Cmp. clear Cmp.
    assert (Cdt' : id (rw_cells psegs m (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz dt)])) by exact Cdt. clear Cdt.
    assert (Cadl' : id (rw_cells psegs m (pv + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz adl)])) by exact Cadl. clear Cadl.
    unfold A_SKH_K4 in *.
    (*       the store kit's lia runs over every arithmetic fact; the mod facts copied out of G serve no store here (G itself stays) *)
    clear S8 SP32 W32.
    (* KI_HEAD inline: add a1,s10,32 ; add s5,s10,112 ; sb a0,14(s9) ; li a0,1 ; sw zero,0(s5) *)
    zstep. zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    (* ==== + 0x15c: ZS_I ==== *)
    rewrite HSHF.
    eapply (A_serZsA.zs_iA AI HSM0 FREL FFLAG Q RNG L ast LB _ WT S SP F0 lo W1 pv n tin tout adl dt mp (-8) (-8) (-8) (-8) 4
              str slack s m _ FLW F fc);
      [ exact GEO0 | exact OBJ | exact Ctin' | exact Ctout' | exact Cmp' | exact Cdt' | exact Cadl' | exact Rn | exact Rtin | exact Rtout
      | exact Radl | exact Rdt | exact STR | | ].
    { unfold kinvA. split.
      - eapply A_serCallA.ser_mem_ownA; [exact G| lia| exact CM| exact MU| exact WM| assumption| exact OWNF].
      - split; [eapply (A_serKeptA.ser_keep_stepA LB WT _ m m); [exact KP0| exact MU| exact OWNK]|].
        split; [exact WM|].
        split; [unfold A_serU32A.scellsA; exact SC|].
        lazymatch type of SC with rw_cells psegs ?mm _ _ => kd_frame_done SHF mm F0 end. }
    intros m2 b1 b5 b6 b7 b10 b11 b12 b13 b14 b15 b16 b17 b22 b28 b29 b30 b31 INV2.
    (* ==== + 0x274: inflateMark's long (A_serinfW.ki_mkA) ==== *)
    assert (OGT : forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB WT x -> outside [(lo, SP)] x).
    { intros x Hx KX. pose proof (OGD x Hx KX) as O. cbn [outside] in O |- *. destruct O as (_ & _ & O3 & _). split; [exact O3| exact I]. }
    eapply (ki_mkA AI HSM0 FREL FFLAG Q RNG L ast LB _ WT S SP F0 lo W1 pv mk (-8) (-8) (-8) (-8) (-8) 4 FLW _ m m2 F fc);
      [exact GEO0| exact INV2| exact OGT| exact FC0| exact RMK| exact GMK|].
    intros m3 fc3 c1 c5 c6 c7 c10 c11 c12 c13 c14 c15 c16 c17 c22 c28 c29 c30 c31 FC3 INV3.
    (* ==== + 0x298: inflateGetDictionary into ser_win (A_serinfW.ki_gdA); ser_win's cells are free in any memory ==== *)
    destruct (ser_win_freeA m3) as (junk & HW).
    eapply (ki_gdA AI HSM0 FREL FFLAG Q RNG L ast LB _ WT S SP F0 lo W1 pv rcv (-8) (-8) (-8) (-8) (-8) 4 d FLW junk _ m m3 F fc3);
      [exact GEO0| exact INV3| exact OGD| exact FC3| exact RCV| exact HW| exact WZ0| exact WZK| exact RW| exact RWS| exact (GDX c22)|].
    intros m4 fc4 e1 e5 e6 e7 e10 e11 e12 e13 e14 e15 e16 e17 e28 e29 e30 e31 FC4 INV4.
    (* ==== + 0x510: the join, inline: li a0,0 ; li a1,-8 ; sb a1,14(s9) ; j + 0x540 ==== *)
    destruct INV4 as (CM4 & KP4 & WMA4 & SC4 & FR4).
    destruct FR4 as ((hd4 & HD4) & (u32 & U32) & (u48 & U48) & (v64 & V64) & (v80 & V80) & (v96 & V96) & (v112 & V112) & TL4 & SH4).
    unfold kshpA in SH4. cbn [map] in SH4.
    unfold A_serU32A.scellsA in SC4.
    rewrite <- HSHF in SH4. rewrite <- HSHF.
    pose proof (munch_refl [(SP, SP + 16); (F0, F0 + 128); (SHF, SHF + 16)] m4) as MU4.
    pose proof (wmono_refl psegs m4) as WM4.
    pose proof CM4 as (_ & MI4 & _).
    unfold A_SKH_JI.
    zstep. zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep.
    eapply K; [exact FC4|].
    unfold kinvA. split.
    - eapply A_serCallA.ser_mem_ownA; [exact G| lia| exact CM4| exact MU4| exact WM4| assumption| exact OWNF].
    - split; [eapply (A_serKeptA.ser_keep_stepA LB WT _ m m4); [exact KP4| exact MU4| exact OWNK]|].
      split; [first [exact WMA4 | eapply wmono_trans; [exact WMA4| exact WM4]]|].
      split; [unfold A_serU32A.scellsA; rewrite <- ?app_assoc in SC4 |- *; exact SC4|].
      lazymatch type of SC4 with rw_cells psegs ?mm _ _ => kd_frame_done SHF mm F0 end.
  Qed.
End KinfBody.
