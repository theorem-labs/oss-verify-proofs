(*              (ASan deflate,                      item 5): deflateResetKeep on the set-16 dsl ASan image from + 0xd8
   (the state checks passed) to _tr_init's entry, and [adrkA_enter] = A_drkF's head and this. The resets, with
   __asan_memset(strm + 40, 0, 16) through A_dkitF.amsR and the null checksum through A_drkStmt's contracts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF A_drkF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.

(** the writes of the reset (adrkA_enter's munch) *)
Definition drk_ws (sp pv S : Z) : list (Z * Z) :=
  [(sp - 48 - 4096, sp); (shadow_of (sp - 48 - 4096), shadow_of (sp - 48));
   (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104); (S + 8, S + 12); (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)].

(** the shadow of an application range apart from the stack window is apart from the window's shadow *)
Lemma sh_apart_win : forall P len sp, 0 <= P -> 0 < len -> 0 <= sp - 48 - 4096 -> sp mod 16 = 0 ->
  (P + len <= sp - 48 - 4096 \/ sp - 48 <= P) ->
  shadow_of P + Z.of_nat (nshz P len) <= shadow_of (sp - 48 - 4096) \/ shadow_of (sp - 48) <= shadow_of P.
Proof.
  intros P len sp P0 L S0 H16 H. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma win_nshz : forall sp, sp mod 16 = 0 -> 0 <= sp - 48 - 4096 ->
  Z.of_nat (nshz (sp - 48 - 4096) 4096) = 512 /\ shadow_of (sp - 48) = shadow_of (sp - 48 - 4096) + 512.
Proof.
  intros sp H16 H0. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Section Walk.
Context {rc : runConstT}.
Hypothesis MSR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR.
Hypothesis AD0 : adler0_runA.
Hypothesis CK0 : crc0_runA.

(** + 0xd8 to __asan_memset's return (+ 0x108): total_in := 0 and the memset of total_out / msg *)
Lemma adrk_ms : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (tin : word) (tom : list byte)
    (x1 x3 x4 x5 x6 x7 x9 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 a2 a3 a4 : word),
  drkA_geo sp lo pv S -> drkA_fp RNG sp pv S ->
  stk psegs m lo (sp - 48) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 48) 4096 ->
  rw_cells psegs m (pv + 16) [C8 tin] -> rw_cells psegs m (pv + 40) [CB 16 tom] ->
  shz0 psegs m pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m (pv + 40) 16 ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     munch [(pv + 16, pv + 24); (pv + 40, pv + 56); (sp - 48 - 4096, sp - 48);
            (shadow_of (sp - 48 - 4096), shadow_of (sp - 48))] m m1 ->
     wmono psegs m m1 -> mem_inv psegs m1 -> stk_shz0 psegs m1 (sp - 48) 4096 ->
     rw_cells psegs m1 (pv + 16) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16)] ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 (A_DRK + 0x108)) (Z_to_bv 64 (sp - 48)) x3 x4 t0' t1' t2' (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 88))
                (Z_to_bv 64 (pv + 40)) a1' a2' a3' a4' a5' a6' a7'
                (Z_to_bv 64 SHB) (Z_to_bv 64 pv) (Z_to_bv 64 (shadow_of (pv + 56))) x21 x22 x23 x24 x25 x26 x27
                t3' t4' t5' t6')
           F (Z_to_bv 64 (A_DRK + 0x108)) fc None m1 (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
             a2 a3 a4 x15 x16 x17 (Z_to_bv 64 SHB) x19 (Z_to_bv 64 (shadow_of (pv + 56))) x21 x22 x23 x24 x25 x26 x27
             x28 x29 x30 x31)
        F (Z_to_bv 64 (A_DRK + 0xd8)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m tin tom x1 x3 x4 x5 x6 x7 x9 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    x31 a2 a3 a4 GEO FP ST MI RT SSTK CTI CTO SZP AWIN K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RWIN).
  unfold A_DRK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  pose proof (win_nshz sp SP16 ltac:(lia)) as (NW & EW).
  (* the stack window's shadow as one opaque base SSW: in the shadow band, apart from pv *)
  assert (SSWB : 2147450880 <= shadow_of (sp - 48 - 4096) /\ shadow_of (sp - 48 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  unfold stk_shz0, shz0 in SSTK. rewrite (nshz_al (sp - 48 - 4096) 4096) in SSTK by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (4096 / 8)) with 512%nat in SSTK.
  set (SSW := shadow_of (sp - 48 - 4096)) in *.
  assert (ESSW : id (SSW = shadow_of (sp - 48 - 4096))) by reflexivity. clearbody SSW.
  rewrite EW in *.
  assert (PVSSW : pv + 112 <= SSW \/ SSW + 512 <= pv) by (clear - PVM SSWB; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS. unfold SHB in SZP, RPVS.
  unfold shadow_of, SHB.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVPW : SVP + 14 <= SSW \/ SSW + 512 <= SVP).
  { unfold id in ESVP, ESSW. pose proof (sh_apart_win pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) SP16
      ltac:(clear - PVA LO; lia)) as D.
    rewrite (nshz_al pv 112) in D by (Z.div_mod_to_equations; lia). change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in D.
    rewrite EW, <- ESSW in D. unfold shadow_of, SHB in D. rewrite <- ESVP in D. lia. }
  (* the store tactic's disjointness checks need the lengths of the zero runs *)
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  pose proof (munch_refl [(pv + 16, pv + 24); (pv + 40, pv + 56); (sp - 48 - 4096, sp - 48); (SSW, SSW + 512)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* add a0,a1,16 ; srl a2,a0,3 ; add a2,a2,s2 ; lbu shadow(pv + 16) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 16) 2. sh_rd SZP 2. zstep. zstep. if_false.
  (* add a0,a1,40 ; sd zero,16(a1) ; mv s3,a1 ; add s1,a1,88 ; li a2,16 ; li a1,0 ; jal __asan_memset *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* __asan_memset(pv + 40, 0, 16): its facts at the current memory M1 *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
    assert (SZP1 : shz0 psegs M1 pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SH40 : 0 < 16 -> shz psegs M1 (pv + 40) 16 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win M1 (pv + 40) 16)
      by (intros _; split;
          [ exact (shz_sub M1 pv 112 (pv + 40) 16 (shz0_shz psegs M1 pv 112 ltac:(lia) ltac:(lia) SZP1)
                     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          | exact (asan_win_wmono m M1 _ _ AWIN WM)]);
    assert (SST1 : stk_shz0 psegs M1 (sp - 48) 4096)
      by (unfold stk_shz0, shz0; rewrite (nshz_al (sp - 48 - 4096) 4096) by (Z.div_mod_to_equations; lia);
          change (Z.to_nat (4096 / 8)) with 512%nat; unfold id in ESSW; rewrite <- ESSW; exact SSTK);
    assert (RT1 : rt_cellsA M1)
      by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia);
    pose proof (proj2 (stk_split psegs M1 lo (sp - 48 - 4096) (sp - 48) ST ltac:(lia))) as STW;
    assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped M1 (sp - 48 - 4096) 4096)
      by (eapply stk_mappedA; [exact STW| lia| lia| lia])
  end.
  assert (RSTKW : rng RNG (sp - 48 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  assert (RPV40 : rng RNG (pv + 40) 16) by (eapply rng_sub; [exact RPV| lia| lia]).
  eapply (amsR MSR RNG Q _ F fc) with (spc := sp - 48) (D := pv + 40) (c := 0) (n := 16) (junk := tom);
    [ f_equal; lia | lia | lia | lia | lia | lia | exact CTO | exact SH40 | exact RT1 | exact MI
    | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SST1 | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - PVA LO; lia
    | exact RIMG | exact RSTKW | exact RPV40 | intros _; exact RWIN | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NW in MU1.
  unfold id in ESSW. rewrite <- ESSW in MU1.
  rewrite ret_pc_even by lia.
  assert (CTI1 : rw_cells psegs m1 (pv + 16) [C8 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [eassumption| exact MU1| exact WM1| disj]).
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in DC by (apply bv_eq; reflexivity).
  eapply K; [ | exact (wmono_trans psegs _ _ _ WM WM1) | exact MI1 | exact SZ1 | exact CTI1 | exact DC ].
  eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU1]];
    unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
Qed.

(** carry a cell / shadow fact across a callee's munch *)
Local Ltac trc H MUc WMc :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs) by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc| disj]);
      clear H; rename H' into H
    end
  end.
Local Ltac trb H MUc :=
  lazymatch type of H with u8ro ?sg ?m0 ?A ?bs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : u8ro sg m1 A bs) by (unfold u8ro in *; eapply bytes_at_transport; [exact H| exact MUc| disj]);
      clear H; rename H' into H
    end
  end.

(** + 0x1a0 to _tr_init's entry, with W the wrapper after the reset: status := W == 2 ? GZIP : INIT, the null checksum
    of that wrapper into adler, last_flush := -2 *)
Lemma adrk_st : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st pb W : Z) (adl lf gz : word) (lv mt : Z)
    (x3 x4 x21 x22 x23 x24 x25 x26 x27 y1 t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  drkA_geo sp lo pv S -> drkA_fp RNG sp pv S ->
  stk psegs m lo (sp - 48) -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 2)] -> rw_cells psegs m (pv + 96) [C8 adl] ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 pb)] ->
  rw_cells psegs m (S + 32) [C8 (Z_to_bv 64 pb); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 W)] ->
  rw_cells psegs m (S + 76) [C4 lf] ->
  rw_cells psegs m (S + 56) [C8 gz] -> rw_cells psegs m (S + 196) [C4 (Z_to_bv 64 lv)] ->
  rw_cells psegs m (S + 5928) [C4 (Z_to_bv 64 mt)] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
  0 <= W < 2 ^ 31 -> -2 ^ 31 <= lv < 2 ^ 31 -> -2 ^ 31 <= mt < 2 ^ 31 ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     munch [(sp - 48 - 4096, sp - 48); (pv + 96, pv + 104); (S + 8, S + 12); (S + 76, S + 80); (S + 56, S + 64)] m m' ->
     wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 48) ->
     rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
     rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 2)] ->
     rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 (if W =? 2 then 0 else 1))] ->
     rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (if W =? 2 then 57 else 42))] ->
     rw_cells psegs m' (S + 16) [C8 (Z_to_bv 64 pb)] ->
     rw_cells psegs m' (S + 32) [C8 (Z_to_bv 64 pb); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 W)] ->
     rw_cells psegs m' (S + 76) [C4 (Z_to_bv 64 (-2))] ->
     rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 196) [C4 (Z_to_bv 64 lv)] ->
     rw_cells psegs m' (S + 5928) [C4 (Z_to_bv 64 mt)] ->
     shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 A_DRK_RA) (Z_to_bv 64 (sp - 48)) x3 x4 y5 y6 y7 (Z_to_bv 64 S)
                (Z_to_bv 64 (if lv =? 0 then mt else 0))
                (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
                (Z_to_bv 64 SHB) (Z_to_bv 64 pv) (Z_to_bv 64 (shadow_of (pv + 56))) x21 x22 x23 x24 x25 x26 x27
                y28 y29 y30 y31)
           F (Z_to_bv 64 AddrA.f__tr_init) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 48)) x3 x4 t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (pv + 88)) a0 (Z_to_bv 64 W)
             a2 a3 a4 a5 a6 a7 (Z_to_bv 64 SHB) (Z_to_bv 64 pv) (Z_to_bv 64 (shadow_of (pv + 56)))
             x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (Z_to_bv 64 (A_DRK + 0x1a0)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st pb W adl lf gz lv mt x3 x4 x21 x22 x23 x24 x25 x26 x27 y1 t0 t1 t2 a0 a2 a3 a4 a5 a6
    a7 t3 t4 t5 t6 GEO FP ST MI RT CSZ CDT CAD C0 C16 C32 C76 C56 C196 C5928 SZP SZS WR LVR MTR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RWIN).
  unfold A_DRK, A_DRK_RA in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS.
  unfold shadow_of, SHB.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(sp - 48 - 4096, sp - 48); (pv + 96, pv + 104); (S + 8, S + 12); (S + 76, S + 80); (S + 56, S + 64)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* li a0,2 ; beq a1,a0 *)
  zstep. zstep.
  destruct (Z.eq_dec W 2) as [W2|W2].
  - (* GZIP: li a2,57 *)
    brF_t K6. clear K6. zstep.
    (* + 0x1b4: add a0,s0,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; li a3,2 ; sw a2,0(a0) ; li a0,0 ; bne a1,a3 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. zstep. zstep. zstep. brF_f K7. clear K7.
    (* li a1,0 ; li a2,0 ; jal crc32 *)
    zstep. zstep. zstep.
    assert (RSc : rng RNG (sp - 48 - 144) 144) by (eapply rng_sub; [exact RSTK| lia| lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
      assert (RTc : rt_cellsA M2) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
    end.
    eapply (CK0 RNG F fc (sp - 48) lo Q _);
      [ lia | lia | lia | unfold HIGHMEM_LO; lia | exact ST | exact MI | exact RTc | exact RIMG | exact RSc | ].
    intros mc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MUc WMc MIc RTc' STc.
    rewrite ret_pc_even by lia.
    trc CSZ MUc WMc. trc CDT MUc WMc. trc CAD MUc WMc. trc C0 MUc WMc. trc C16 MUc WMc. trc C32 MUc WMc.
    trc C76 MUc WMc. trc C56 MUc WMc. trc C196 MUc WMc. trc C5928 MUc WMc. trb SZP MUc. trb SZS MUc.
    assert (MU' : munch [(sp - 48 - 4096, sp - 48); (pv + 96, pv + 104); (S + 8, S + 12); (S + 76, S + 80); (S + 56, S + 64)] m mc)
      by (eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MUc]];
          unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia).
    clear MU MUc. rename MU' into MU.
    pose proof (wmono_trans psegs _ _ _ WM WMc) as WM'. clear WM. rename WM' into WM.
    clear ST MI. rename STc into ST. rename MIc into MI.
    (* j + 0x1f4 *)
    zstep.
    (* + 0x1f4: add a1,s3,96 ; srl ; add ; lbu shadow(pv + 96) ; bnez ; sd a0,0(a1) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 96) 12. sh_rd SZP 12. zstep. zstep. if_false. zstep.
    (* + 0x20c (zlib 1.4): add a0,s0,76 ; srl ; add ; lb shadow(S + 76) ; bnez ; li a1,-2 ; add a0,s0,56 ;
       sw a1,76(s0) = last_flush *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add ; lbu shadow(S + 56) ; bnez ; sd zero,56(s0) = gzhead *)
    zstep. zstep. sh_atx ESVS SVS S (S + 56) 7. sh_rd SZS 7. zstep. zstep. if_false. zstep.
    (* add a0,s0,196 ; srl ; add ; lb shadow(S + 196) ; bnez ; lw a0 = level ; beqz *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. rewrite (sx32_small lv) by lia. zstep.
    rewrite (proj2 (Z.eqb_eq W 2) W2) in K.
    destruct (Z.eq_dec lv 0) as [LV0|LV0].
    + (* level 0: lui ; addw ; add a0 = S + 5928 ; srl ; add ; lb shadow ; bnez ; lw s1 = matches ; mv a0,s0 ; jal *)
      rewrite (proj2 (Z.eqb_eq lv 0) LV0) in K. subst lv.
      brF_t K8. clear K8.
      zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 5928) 741. sh_rd SZS 741. zstep.
      replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
      zstep. if_false. zstep. rewrite (sx32_small mt) by lia.
      zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M3 _) =>
        assert (RT3 : rt_cellsA M3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
      end.
      eapply K; [ exact MU | exact WM | exact MI | exact RT3 | exact ST | exact CSZ | exact CDT | exact CAD | exact C0
                | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
                | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                  exact SZP
                | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS;
                  exact SZS ].
    + (* level <> 0: li s1,0 ; j ; mv a0,s0 ; jal _tr_init *)
      rewrite (proj2 (Z.eqb_neq lv 0) LV0) in K.
      brF_f K8. clear K8. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M3 _) =>
        assert (RT3 : rt_cellsA M3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
      end.
      eapply K; [ exact MU | exact WM | exact MI | exact RT3 | exact ST | exact CSZ | exact CDT | exact CAD | exact C0
                | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
                | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                  exact SZP
                | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS;
                  exact SZS ].
  - (* INIT: li a2,42 ; j + 0x1b4 *)
    brF_f K6. clear K6. zstep. zstep.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. zstep. zstep. zstep. brF_t K7. clear K7.
    (* + 0x1e8: li a1,0 ; li a2,0 ; jal adler32 *)
    zstep. zstep. zstep.
    assert (RSc : rng RNG (sp - 48 - 160) 160) by (eapply rng_sub; [exact RSTK| lia| lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
      assert (RTc : rt_cellsA M2) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
    end.
    eapply (AD0 RNG F fc (sp - 48) lo Q _);
      [ lia | lia | lia | unfold HIGHMEM_LO; lia | exact ST | exact MI | exact RTc | exact RIMG | exact RSc | ].
    intros mc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MUc WMc MIc RTc' STc.
    rewrite ret_pc_even by lia.
    trc CSZ MUc WMc. trc CDT MUc WMc. trc CAD MUc WMc. trc C0 MUc WMc. trc C16 MUc WMc. trc C32 MUc WMc.
    trc C76 MUc WMc. trc C56 MUc WMc. trc C196 MUc WMc. trc C5928 MUc WMc. trb SZP MUc. trb SZS MUc.
    assert (MU' : munch [(sp - 48 - 4096, sp - 48); (pv + 96, pv + 104); (S + 8, S + 12); (S + 76, S + 80); (S + 56, S + 64)] m mc)
      by (eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MUc]];
          unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia).
    clear MU MUc. rename MU' into MU.
    pose proof (wmono_trans psegs _ _ _ WM WMc) as WM'. clear WM. rename WM' into WM.
    clear ST MI. rename STc into ST. rename MIc into MI.
    (* + 0x1f4 *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 96) 12. sh_rd SZP 12. zstep. zstep. if_false. zstep.
    (* + 0x20c (zlib 1.4): add a0,s0,76 ; srl ; add ; lb shadow(S + 76) ; bnez ; li a1,-2 ; add a0,s0,56 ;
       sw a1,76(s0) = last_flush *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add ; lbu shadow(S + 56) ; bnez ; sd zero,56(s0) = gzhead *)
    zstep. zstep. sh_atx ESVS SVS S (S + 56) 7. sh_rd SZS 7. zstep. zstep. if_false. zstep.
    (* add a0,s0,196 ; srl ; add ; lb shadow(S + 196) ; bnez ; lw a0 = level ; beqz *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. rewrite (sx32_small lv) by lia. zstep.
    rewrite (proj2 (Z.eqb_neq W 2) W2) in K.
    destruct (Z.eq_dec lv 0) as [LV0|LV0].
    + (* level 0: lui ; addw ; add a0 = S + 5928 ; srl ; add ; lb shadow ; bnez ; lw s1 = matches ; mv a0,s0 ; jal *)
      rewrite (proj2 (Z.eqb_eq lv 0) LV0) in K. subst lv.
      brF_t K8. clear K8.
      zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 5928) 741. sh_rd SZS 741. zstep.
      replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
      zstep. if_false. zstep. rewrite (sx32_small mt) by lia.
      zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M3 _) =>
        assert (RT3 : rt_cellsA M3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
      end.
      eapply K; [ exact MU | exact WM | exact MI | exact RT3 | exact ST | exact CSZ | exact CDT | exact CAD | exact C0
                | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
                | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                  exact SZP
                | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS;
                  exact SZS ].
    + (* level <> 0: li s1,0 ; j ; mv a0,s0 ; jal _tr_init *)
      rewrite (proj2 (Z.eqb_neq lv 0) LV0) in K.
      brF_f K8. clear K8. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M3 _) =>
        assert (RT3 : rt_cellsA M3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
      end.
      eapply K; [ exact MU | exact WM | exact MI | exact RT3 | exact ST | exact CSZ | exact CDT | exact CAD | exact C0
                | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
                | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                  exact SZP
                | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS;
                  exact SZS ].
Qed.

(** + 0x108 (back from __asan_memset) to _tr_init's entry: data_type, pending, pending_out, wrap, status, the null
    checksum, adler, last_flush *)
Lemma adrk_tail : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf : Z) (dt adl : word) (st pb : Z) (po pend : word) (wr : Z) (lf gz : word) (lv mt : Z)
    (x3 x4 x21 x22 x23 x24 x25 x26 x27 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  drkA_geo sp lo pv S -> drkA_fp RNG sp pv S ->
  stk psegs m lo (sp - 48) -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m (pv + 88) [C4 dt] -> rw_cells psegs m (pv + 96) [C8 adl] ->
  drk_state m pv S st pb po pend wr lf -> drk_state14 m S gz lv mt ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
  0 <= pb < 2 ^ 64 -> -2 ^ 31 < wr < 2 ^ 31 -> -2 ^ 31 <= lv < 2 ^ 31 -> -2 ^ 31 <= mt < 2 ^ 31 ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     munch [(sp - 48 - 4096, sp - 48); (pv + 88, pv + 104); (S + 8, S + 12); (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)] m m' ->
     wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 48) ->
     rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
     rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 2)] -> rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 (drk_adler wr))] ->
     drk_state m' pv S (drk_status wr) pb (Z_to_bv 64 pb) (Z_to_bv 64 0) (drk_wrap wr) (Z_to_bv 64 (-2)) ->
     drk_state14 m' S (Z_to_bv 64 0) lv mt ->
     shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 A_DRK_RA) (Z_to_bv 64 (sp - 48)) x3 x4 y5 y6 y7 (Z_to_bv 64 S)
                (Z_to_bv 64 (if lv =? 0 then mt else 0))
                (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
                (Z_to_bv 64 SHB) (Z_to_bv 64 pv) (Z_to_bv 64 (shadow_of (pv + 56))) x21 x22 x23 x24 x25 x26 x27
                y28 y29 y30 y31)
           F (Z_to_bv 64 AddrA.f__tr_init) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 (A_DRK + 0x108)) (Z_to_bv 64 (sp - 48)) x3 x4 t0 t1 t2 (Z_to_bv 64 (pv + 56))
             (Z_to_bv 64 (pv + 88)) (Z_to_bv 64 (pv + 40)) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 SHB) (Z_to_bv 64 pv) (Z_to_bv 64 (shadow_of (pv + 56))) x21 x22 x23 x24 x25 x26 x27
             t3 t4 t5 t6)
        F (Z_to_bv 64 (A_DRK + 0x108)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf dt adl st pb po pend wr lf gz lv mt x3 x4 x21 x22 x23 x24 x25 x26 x27
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 GEO FP ST MI RT CSZ CDT CAD STATE STATE14 SZP SZS PBR WRR LVR MTR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RWIN).
  destruct STATE as (C0 & C16 & C32 & C76).
  destruct STATE14 as (C56 & C196 & C5928).
  unfold A_DRK, A_DRK_RA in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS.
  unfold shadow_of, SHB.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(sp - 48 - 4096, sp - 48); (pv + 88, pv + 104); (S + 8, S + 12); (S + 32, S + 52);
                          (S + 76, S + 80); (S + 56, S + 64)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* srl a0,s1,3 ; add a0,a0,s2 ; lb shadow(pv + 88) ; bnez ; li a0,2 ; sw a0,0(s1) *)
  zstep. zstep. sh_atx ESVP SVP pv (pv + 88) 11. sh_rd SZP 11. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. zstep.
  (* lbu a0,0(s4) = shadow(pv + 56) ; bnez ; ld s0,0(s0) = S *)
  sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep.
  (* add a0,s0,40 ; srl a1 ; add a1 ; lbu shadow(S + 40) ; bnez ; sd zero,40(s0) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 40) 5. sh_rd SZS 5. zstep. zstep. if_false. zstep.
  (* add a0,s0,16 ; srl ; add ; lbu shadow(S + 16) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. zstep. if_false.
  (* add a0,s0,32 ; srl ; add ; lbu shadow(S + 32) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 32) 4. sh_rd SZS 4. zstep. zstep. if_false.
  (* ld a1,16(s0) ; add a0,s0,48 ; srl a2,a0,3 ; sd a1,32(s0) ; add a2,a2,s2 ; lb shadow(S + 48) ; bnez *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* lw a1,0(a0) = wrap ; bgez a1 *)
  zstep. rewrite (sx32_small wr) by lia. zstep.
  destruct (Z_lt_le_dec wr 0) as [WN|WP].
  - (* wrap < 0: lb shadow(S + 48) ; bnez ; negw a1,a1 ; sw a1,0(a0) *)
    brF_f K5. clear K5.
    sh_rd SZS 6. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. rewrite (swrap_negw_mod wr) by lia. zstep.
    assert (EWR : drk_wrap wr = - wr) by (unfold drk_wrap; destruct (Z.ltb_spec wr 0); lia).
    replace (Z_to_bv 64 (- wr)) with (Z_to_bv 64 (drk_wrap wr)) in * by (rewrite EWR; reflexivity).
    replace (SVP + 7) with (shadow_of (pv + 56))
      by (unfold shadow_of, SHB; unfold id in ESVP; apply (shb_off pv); [lia | lia | exact ESVP | lia | lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (RT1 : rt_cellsA M1) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
    end.
    eapply (adrk_st RNG F fc sp lo pv S Q _ za zf st pb (drk_wrap wr));
      [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT1 | exact CSZ | exact CDT | exact CAD | exact C0
      | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
      | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
        change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP
      | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
        change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS
      | unfold drk_wrap; destruct (Z.ltb_spec wr 0); lia | exact LVR | exact MTR | ].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU2 WM2 MI2 RT2 ST2 CSZ2 CDT2 CAD2 C02 C162 C322
      C762 C562 C1962 C59282 SZP2 SZS2.
    eapply K; [ | exact (wmono_trans psegs _ _ _ WM WM2) | exact MI2 | exact RT2 | exact ST2 | exact CSZ2 | exact CDT2
              | exact CAD2 | split; [exact C02| split; [exact C162| split; [exact C322| exact C762]]]
              | split; [exact C562| split; [exact C1962| exact C59282]] | exact SZP2
              | exact SZS2 ].
    eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
  - brF_t K5. clear K5.
    assert (EWR : drk_wrap wr = wr) by (unfold drk_wrap; destruct (Z.ltb_spec wr 0); lia).
    replace (Z_to_bv 64 wr) with (Z_to_bv 64 (drk_wrap wr)) in * by (rewrite EWR; reflexivity).
    replace (SVP + 7) with (shadow_of (pv + 56))
      by (unfold shadow_of, SHB; unfold id in ESVP; apply (shb_off pv); [lia | lia | exact ESVP | lia | lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (RT1 : rt_cellsA M1) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
    end.
    eapply (adrk_st RNG F fc sp lo pv S Q _ za zf st pb (drk_wrap wr));
      [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT1 | exact CSZ | exact CDT | exact CAD | exact C0
      | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
      | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
        change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP
      | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
        change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS
      | unfold drk_wrap; destruct (Z.ltb_spec wr 0); lia | exact LVR | exact MTR | ].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU2 WM2 MI2 RT2 ST2 CSZ2 CDT2 CAD2 C02 C162 C322
      C762 C562 C1962 C59282 SZP2 SZS2.
    eapply K; [ | exact (wmono_trans psegs _ _ _ WM WM2) | exact MI2 | exact RT2 | exact ST2 | exact CSZ2 | exact CDT2
              | exact CAD2 | split; [exact C02| split; [exact C162| split; [exact C322| exact C762]]]
              | split; [exact C562| split; [exact C1962| exact C59282]] | exact SZP2
              | exact SZS2 ].
    eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
Qed.

End Walk.

(** [adrkA_enter] = the head (A_drkF), the memset step and the tail *)
Section Enter.
Context {rc : runConstT}.
Theorem adrkA_enter_ok : adrkA_enter.
Proof.
  unfold adrkA_enter.
  intros MSR AD0 CK0 RNG F fc sp lo pv S Q m tin tom za zf dt adl st pb po pend wr lf gz lv mt
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT SSTK STRM STATE STATE14 SZP SZS AWIN ZA ZF SOK PBR WRR LVR MTR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct STRM as (CTI & CTO & CSZ & CDT & CAD).
  destruct STATE as (C0 & C16 & C32 & C76).
  destruct STATE14 as (C56 & C196 & C5928).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  (* the shadow ranges the stores must miss, as atoms *)
  pose proof (win_nshz sp SP16 ltac:(lia)) as (NW & EW).
  assert (NPV : Z.of_nat (nshz pv 112) = 14) by (rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (NS : Z.of_nat (nshz S 5968) = 746) by (rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (SHPV : 2147450880 <= shadow_of pv /\ shadow_of pv + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHS : 2147450880 <= shadow_of S /\ shadow_of S + 746 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHW : 2147450880 <= shadow_of (sp - 48 - 4096) /\ shadow_of (sp - 48 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (WPV : shadow_of pv + 14 <= shadow_of (sp - 48 - 4096) \/ shadow_of (sp - 48 - 4096) + 512 <= shadow_of pv).
  { pose proof (sh_apart_win pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(clear - PVA LO; lia)) as D.
    rewrite NPV, EW in D. exact D. }
  assert (WS : shadow_of S + 746 <= shadow_of (sp - 48 - 4096) \/ shadow_of (sp - 48 - 4096) + 512 <= shadow_of S).
  { pose proof (sh_apart_win S 5968 sp ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(clear - SA LO; lia)) as D.
    rewrite NS, EW in D. exact D. }
  rewrite EW in K.
  (* the head *)
  eapply adrk_head;
    [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact CSZ | exact C0 | exact SZP | exact SZS | exact ZA
    | exact ZF | exact SOK | ].
  intros m0 a2 a3 a4 MU0 WM0 MI0 RT0 ST0 FR0 CSZ0 C00 SZP0 SZS0.
  assert (CTI0 : rw_cells psegs m0 (pv + 16) [C8 tin]) by (eapply rw_cells_transport; [exact CTI| exact MU0| exact WM0| disj]).
  assert (CTO0 : rw_cells psegs m0 (pv + 40) [CB 16 tom]) by (eapply rw_cells_transport; [exact CTO| exact MU0| exact WM0| disj]).
  assert (CDT0 : rw_cells psegs m0 (pv + 88) [C4 dt]) by (eapply rw_cells_transport; [exact CDT| exact MU0| exact WM0| disj]).
  assert (CAD0 : rw_cells psegs m0 (pv + 96) [C8 adl]) by (eapply rw_cells_transport; [exact CAD| exact MU0| exact WM0| disj]).
  assert (C160 : rw_cells psegs m0 (S + 16) [C8 (Z_to_bv 64 pb)])
    by (eapply rw_cells_transport; [exact C16| exact MU0| exact WM0| disj]).
  assert (C320 : rw_cells psegs m0 (S + 32) [C8 po; C8 pend; C4 (Z_to_bv 64 wr)])
    by (eapply rw_cells_transport; [exact C32| exact MU0| exact WM0| disj]).
  assert (C760 : rw_cells psegs m0 (S + 76) [C4 lf]) by (eapply rw_cells_transport; [exact C76| exact MU0| exact WM0| disj]).
  assert (C560 : rw_cells psegs m0 (S + 56) [C8 gz]) by (eapply rw_cells_transport; [exact C56| exact MU0| exact WM0| disj]).
  assert (C1960 : rw_cells psegs m0 (S + 196) [C4 (Z_to_bv 64 lv)])
    by (eapply rw_cells_transport; [exact C196| exact MU0| exact WM0| disj]).
  assert (C59280 : rw_cells psegs m0 (S + 5928) [C4 (Z_to_bv 64 mt)])
    by (eapply rw_cells_transport; [exact C5928| exact MU0| exact WM0| disj]).
  assert (SST0 : stk_shz0 psegs m0 (sp - 48) 4096)
    by (unfold stk_shz0; eapply shz0_transport; [exact SSTK| exact MU0| rewrite NW; disj]).
  pose proof (asan_win_wmono m m0 _ _ AWIN WM0) as AWIN0.
  (* the memset step *)
  eapply (adrk_ms MSR);
    [ exact GEO0 | exact FP0 | exact ST0 | exact MI0 | exact RT0 | exact SST0 | exact CTI0 | exact CTO0 | exact SZP0
    | exact AWIN0 | ].
  intros m1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU1 WM1 MI1 SST1 CTI1 CTO1.
  assert (RT1 : rt_cellsA m1)
    by (eapply rt_cellsA_hiW; [exact RT0| exact MU1| exact WM1|]; repeat constructor; cbn [fst]; lia).
  assert (ST1 : stk psegs m1 lo (sp - 48)) by (eapply stk_wmonoA; [exact ST0| lia| exact WM1]).
  assert (CSZ1 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)])
    by (eapply rw_cells_transport; [exact CSZ0| exact MU1| exact WM1| disj]).
  assert (CDT1 : rw_cells psegs m1 (pv + 88) [C4 dt]) by (eapply rw_cells_transport; [exact CDT0| exact MU1| exact WM1| disj]).
  assert (CAD1 : rw_cells psegs m1 (pv + 96) [C8 adl]) by (eapply rw_cells_transport; [exact CAD0| exact MU1| exact WM1| disj]).
  assert (C01 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)])
    by (eapply rw_cells_transport; [exact C00| exact MU1| exact WM1| disj]).
  assert (C161 : rw_cells psegs m1 (S + 16) [C8 (Z_to_bv 64 pb)])
    by (eapply rw_cells_transport; [exact C160| exact MU1| exact WM1| disj]).
  assert (C321 : rw_cells psegs m1 (S + 32) [C8 po; C8 pend; C4 (Z_to_bv 64 wr)])
    by (eapply rw_cells_transport; [exact C320| exact MU1| exact WM1| disj]).
  assert (C761 : rw_cells psegs m1 (S + 76) [C4 lf]) by (eapply rw_cells_transport; [exact C760| exact MU1| exact WM1| disj]).
  assert (C561 : rw_cells psegs m1 (S + 56) [C8 gz]) by (eapply rw_cells_transport; [exact C560| exact MU1| exact WM1| disj]).
  assert (C1961 : rw_cells psegs m1 (S + 196) [C4 (Z_to_bv 64 lv)])
    by (eapply rw_cells_transport; [exact C1960| exact MU1| exact WM1| disj]).
  assert (C59281 : rw_cells psegs m1 (S + 5928) [C4 (Z_to_bv 64 mt)])
    by (eapply rw_cells_transport; [exact C59280| exact MU1| exact WM1| disj]).
  assert (SZP1 : shz0 psegs m1 pv 112) by (eapply shz0_transport; [exact SZP0| exact MU1| rewrite NPV; disj]).
  assert (SZS1 : shz0 psegs m1 S 5968) by (eapply shz0_transport; [exact SZS0| exact MU1| rewrite NS; disj]).
  assert (FR1 : drkA_frame sp m1 x1 x8 x9 x18 x19 x20)
    by (unfold drkA_frame in *; eapply rw_cells_transport; [exact FR0| exact MU1| exact WM1| disj]).
  (* the tail *)
  eapply (adrk_tail AD0 CK0);
    [ exact GEO0 | exact FP0 | exact ST1 | exact MI1 | exact RT1 | exact CSZ1 | exact CDT1 | exact CAD1
    | split; [exact C01| split; [exact C161| split; [exact C321| exact C761]]]
    | split; [exact C561| split; [exact C1961| exact C59281]] | exact SZP1 | exact SZS1 | exact PBR
    | exact WRR | exact LVR | exact MTR | ].
  intros m2 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU2 WM2 MI2 RT2 ST2 CSZ2 CDT2 CAD2 STATE2 STATE142 SZP2 SZS2.
  assert (CTI2 : rw_cells psegs m2 (pv + 16) [C8 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact CTI1| exact MU2| exact WM2| disj]).
  assert (CTO2 : rw_cells psegs m2 (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16)])
    by (eapply rw_cells_transport; [exact CTO1| exact MU2| exact WM2| disj]).
  assert (SST2 : stk_shz0 psegs m2 (sp - 48) 4096)
    by (unfold stk_shz0 in *; eapply shz0_transport; [exact SST1| exact MU2| rewrite NW; disj]).
  assert (FR2 : drkA_frame sp m2 x1 x8 x9 x18 x19 x20)
    by (unfold drkA_frame in *; eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| disj]).
  eapply K;
    [ | exact (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM0 WM1) WM2) | exact MI2 | exact RT2 | exact ST2
      | exact SST2 | exact FR2
      | split; [exact CTI2| split; [exact CTO2| split; [exact CSZ2| split; [exact CDT2| exact CAD2]]]]
      | exact STATE2 | exact STATE142 | exact SZP2 | exact SZS2 ].
  rewrite EW in MU1.
  eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [| exact MU0]| eapply munch_weaken; [| exact MU1]]
                      | eapply munch_weaken; [| exact MU2]];
    unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
Qed.

End Enter.
