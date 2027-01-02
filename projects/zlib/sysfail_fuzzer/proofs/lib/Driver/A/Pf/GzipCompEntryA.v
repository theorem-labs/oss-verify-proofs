(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzStateA StackA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA GzWriteSA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ab3_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr.
#[local] Abbreviation ab3_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size.
#[local] Abbreviation sys_cells := (TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent).

 
Lemma gzcm_wz_unsignedA : forall w : word, Z_to_bv 64 (bv_unsigned w) = w.
Proof.
  intros w. apply bv_eq. pose proof (bv_unsigned_in_range _ w) as R. unfold bv_modulus in R.
  rewrite unsigned_lit by lia. reflexivity.
Qed.

 
Lemma gzcm_nshz_leA : forall a n n', 0 <= a -> 0 < n <= n' -> Z.of_nat (nshz a n) <= Z.of_nat (nshz a n').
Proof.
  intros a n n' Ha Hn. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

 
Section GzCompCellsA.
  Variable segs : list Segment.

  Lemma gzcm_cells_splitA : forall (m : mem) (A : Z) (pre : list cell) (c : cell) (post : list cell),
    rw_cells segs m A (pre ++ c :: post) ->
    rw_cells segs m A pre /\ rw_cells segs m (A + Z.of_nat (cells_size pre)) [c]
    /\ rw_cells segs m (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) post.
  Proof using.
    intros m A pre c post H.
    apply (proj1 (Malloc_ifaceP.rw_cells_app segs m A pre (c :: post))) in H. destruct H as [H1 H2].
    apply (proj1 (Malloc_ifaceP.rw_cells_app segs m _ [c] post)) in H2. destruct H2 as [H2 H3].
    cbn [cells_size] in H3. rewrite Nat.add_0_r in H3.
    split; [exact H1|]. split; [exact H2| exact H3].
  Qed.

   
  Lemma gzcm_cells_nthA : forall (m : mem) (A : Z) (cs : list cell) (k : nat),
    rw_cells segs m A cs -> (k < length cs)%nat ->
    rw_cells segs m (A + Z.of_nat (cells_size (firstn k cs))) [nth k cs (CB 0 [])].
  Proof using.
    intros m A cs k H Hk.
    assert (E : cs = firstn k cs ++ nth k cs (CB 0 []) :: skipn (S k) cs).
    { clear H. revert k Hk. induction cs as [|c cs IH]; intros k Hk; [cbn in Hk; exfalso; lia|].
      destruct k as [|k]; [reflexivity|]. cbn [firstn nth skipn app]. f_equal. apply IH. cbn in Hk. lia. }
    rewrite E in H. exact (proj1 (proj2 (gzcm_cells_splitA m A _ _ _ H))).
  Qed.

End GzCompCellsA.

 
Lemma gzcm_fieldsA :
  forall (gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
         (gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
         (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst),
  GzStateA.gzrepA gz_defrep gz_infrep m L p g ->
  rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
  /\ rw_cells psegsAS m (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]
  /\ rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g))]
  /\ gz_ranges g /\ gz_blkA m p.
Proof.
  intros gz_defrep gz_infrep m L p g
    (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT & BLK).
  pose proof (gzcm_cells_nthA psegsAS m p _ 7 CL ltac:(cbn; lia)) as C40.
  pose proof (gzcm_cells_nthA psegsAS m p _ 11 CL ltac:(cbn; lia)) as C64.
  pose proof (gzcm_cells_nthA psegsAS m p _ 27 CL ltac:(cbn; lia)) as C144.
  cbn [GzStateP.gz_cells firstn nth cells_size csize GzStateP.c4 GzStateP.c8] in C40, C64, C144.
  cbn [Nat.add] in C40, C64, C144.
  split; [exact C40|]. split; [exact C64|]. split; [exact C144|]. split; [exact RG| exact BLK].
Qed.

Section GzipCompEntryA.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  

  #[local] Abbreviation sys_cellsA := (TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_addrA := (fun tp : word => errno_addr tp).
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
   
  Variable RESV : list (Z * Z).
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Notation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation repA := (GzStateA.gzrepA gz_defrep gz_infrep).
  #[local] Notation whinvA := (GzCallA.gz_whinvA psegsAS).
  #[local] Notation whinv_cA := (GzCallA.gz_whinv_cA psegsAS).
  #[local] Notation chg := (GzCallA.gz_stk_chgA psegsAS).
   
  #[local] Notation gz_whandleA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzWriteSA.gz_whandleA gz_defrep gz_infrep).
  #[local] Notation gz_whandle_cA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzWriteSA.gz_whandle_cA gz_defrep gz_infrep).
  #[local] Notation gz_comp_zA := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzWriteSA.gz_comp_zA rc RESV).
  #[local] Notation gz_c_post_cA := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzWriteSA.gz_c_post_cA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
    errno_addrA sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep).

   
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis HSYS : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis HERR : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis HBEL : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis HAFP : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis HAPS : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
  Hypothesis HSHB : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
  Hypothesis HIMG : GzCallA.GZA_AHEAP_ABOVE_IMG AddrAS.img_hi AHEAPS.
  Hypothesis FDH : GzStateA.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzStateA.GZA_INFREP_HEAP_FRAME gz_infrep.

   
  Lemma gzcm_atop_geoA : HIGHMEM_LO <= ATOP + 4096 /\ AddrAS.img_hi <= ATOP + 4096.
  Proof. pose proof (@ATOP_lo rc) as H. unfold HIGHMEM_LO. split; lia. Qed.

   
  Lemma gzcm_entryA : forall (D TICKS K : Z) L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    0 <= K <= D ->
    call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (Lof d LBL) p g -> GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL ->
    mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
    /\ (lo + K <= bv_unsigned sp /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= 2 ^ 47
        /\ HIGHMEM_LO <= bv_unsigned sp - K /\ AddrAS.img_hi <= lo)
    /\ (rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (bv_unsigned sp - K) K)
    /\ (p + 248 <= bv_unsigned sp - K \/ bv_unsigned sp <= p)
    /\ shbase_ok psegsAS m /\ gz_fpA RNG p
    /\ (0 < p /\ p + 248 <= ATOP) /\ ATOP <= lo /\ lo <= bv_unsigned sp - D
    /\ (forall k, In k (LB ++ LBL) -> 0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= ATOP).
  Proof.
    intros D TICKS K L RNG m st d LB LBL FK ra sp tp fc lo B p g HK Hpre Hrep HIH.
    destruct gzcm_atop_geoA as (HH & HI).
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (HSYS _ _ _ _ _ _ P6) as (SC & ST & LD).
    destruct P15 as (F1 & F2 & F3 & F4).
    unfold GzCallA.GZA_PAGE in P9.
    assert (HB : forall k, In k (LB ++ LBL) -> 0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (HBEL _ _ _ _ _ _ P1 INB). }
    unfold GzStateA.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
    rewrite Hk in Hk0. injection Hk0 as <-.
    assert (Hin : In k (LB ++ LBL)) by (apply in_or_app; right; exact Hin0).
    assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
    destruct (HB k Hin) as (B0 & BS0 & B1).
    destruct (HAFP _ _ _ _ _ k P1 INB) as (R1 & R2).
    assert (HIk : AddrAS.img_hi <= ab3_addr k) by exact (HIMG _ _ _ _ _ _ P1 INB).
    rewrite Hka in R1, R2, B0, B1, HIk.
    pose proof (gzcm_nshz_leA p 248 (ab3_size k) B0 ltac:(lia)) as NL.
    apply (fun H => ExecF.rng_sub RNG p (ab3_size k) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (ab3_size k))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    split; [exact P10|]. split; [exact ST|].
    split; [repeat split; lia|].
    split; [split; [exact F3 | apply (ExecF.rng_sub RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo)); [exact F1 | lia | lia]]|].
    split; [left; lia|].
    split; [exact (HSHB m P11)|]. split; [exact (conj R1 R2)|].
    split; [lia|]. split; [lia|]. split; [exact LD | exact HB].
  Qed.

   
  Lemma gzcm_cpost_chgA : forall (D TICKS : Z) L RNG m m' st d LB LBL FK ra sp tp fc lo B (X : Z -> Prop),
    call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    chg lo (bv_unsigned sp) m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.
  Proof.
    intros D TICKS L RNG m m' st d LB LBL FK ra sp tp fc lo B X Hpre CHG MI' ST'.
    exact (GzDpostSeqA.gz_call_post_frameA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
             rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
             HPF HSYS HERR HBEL HAPS D TICKS L RNG m m' st d LB LBL FK ra sp tp fc lo B X Hpre CHG MI' ST').
  Qed.

   
  Lemma gzcm_chg_of_munchA : forall (m m' : mem) (K lo sp : Z),
    lo <= sp - K -> munch [(sp - K, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m' -> chg lo sp m m'.
  Proof.
    intros m m' K lo sp HL MU WM. split; [exact WM|].
    intros x Hx. apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [lia | exact I].
  Qed.

   
  Lemma gzcm_rep_chgA : forall (m m' : mem) (Lm : N -> option ablk3) p g LBs lo sp,
    repA m Lm p g -> GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs -> 0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= ATOP) ->
    ATOP <= lo -> chg lo sp m m' -> repA m' Lm p g.
  Proof.
    intros m m' Lm p g LBs lo sp Hrep HIH HB HA (WM & EQ).
    exact (GzStateA.gzrepA_stk_chg gz_defrep gz_infrep m m' Lm p g LBs lo sp FDH FIH Hrep HIH HB HA WM EQ).
  Qed.

  Lemma gzcm_p136_chgA : forall (m m' : mem) (Lm : N -> option ablk3) p g lo sp,
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> chg lo sp m m' ->
    (gz_size g <> 0 -> exists b s k, gz_in g = Some (b, s) /\ Lm b = Some k
       /\ rw_cells psegsAS m (p + 136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in g))]) ->
    (gz_size g <> 0 -> exists b s k, gz_in g = Some (b, s) /\ Lm b = Some k
       /\ rw_cells psegsAS m' (p + 136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in g))]).
  Proof.
    intros m m' Lm p g lo sp Hp HPB HA (WM & EQ) HIN136 HSZ.
    destruct (HIN136 HSZ) as (b & s & k0 & Hin & Hk & Hcell).
    exists b, s, k0. split; [exact Hin|]. split; [exact Hk|].
    apply (GzStateP.rw_cells_agree psegsAS m m' _ _ Hcell WM). intros a Ha.
    unfold GzStateP.c8 in Ha. cbn [cells_size csize] in Ha. apply EQ.
    rewrite wa_unsigned by (pose proof (@ATOP_hi rc); lia). lia.
  Qed.

  Lemma gzcm_whinv_c_chgA : forall (m m' : mem) (Lm : N -> option ablk3) p g lo sp,
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> chg lo sp m m' -> whinv_cA m Lm p g -> whinv_cA m' Lm p g.
  Proof.
    intros m m' Lm p g lo sp Hp HPB HA CHG (HWK & HIN136).
    split; [exact HWK | exact (gzcm_p136_chgA m m' Lm p g lo sp Hp HPB HA CHG HIN136)].
  Qed.

  Lemma gzcm_whinv_chgA : forall (m m' : mem) (Lm : N -> option ablk3) p g lo sp,
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> chg lo sp m m' -> whinvA m Lm p g -> whinvA m' Lm p g.
  Proof.
    intros m m' Lm p g lo sp Hp HPB HA CHG (HWK & HIN136).
    split; [exact HWK | exact (gzcm_p136_chgA m m' Lm p g lo sp Hp HPB HA CHG HIN136)].
  Qed.

   
  Lemma gzcm_heap_keep_chgA : forall (m m' : mem) lo sp a, 0 <= a < ATOP -> ATOP <= lo -> chg lo sp m m' ->
    m' (wa a) = m (wa a).
  Proof.
    intros m m' lo sp a Ha HA (_ & EQ). apply EQ. rewrite wa_unsigned by (pose proof (@ATOP_hi rc); lia). lia.
  Qed.

  Lemma gzcm_path_dirA0A : forall (D T : Z)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rx t0 t1 t2 r0 r1 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r8 r11 t3 t4 t5 t6 fl : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (AL : alayout) (RNG : footprint)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush : Z)
      (ext : list Z) (lo B : Z),
    288 <= D ->
    gz_whandle_cA m d LBL p g ->
    call_preA D T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
    gz_size g <> 0 -> gz_direct g <> 0 -> gz_avail_in g = 0 ->
    munch [(bv_unsigned sp - 288, bv_unsigned sp)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    stk psegsAS m1 lo (bv_unsigned sp - 288) ->
    rw_cells psegsAS m1 (bv_unsigned sp - 288)
      (GzCompPfA.gzc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (gz_comp_zA g ext flush d) st
      (gz_c_post_cA D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
      (GzCompPfA.gzc_ms1 rx (bv_unsigned sp) gp tp t0 t1 t2 r0 r1 p fl a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r8 r11
         t3 t4 t5 t6 F GzCompPfA.GZC_120 fc m1).
  Proof.
    intros D T ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 r0 r1 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r8
      r11 t3 t4 t5 t6 fl F fc m m1 j AL RNG st d LB LBL FK p g flush ext lo B
      HD WH PRE SZ DR AV MU1 WM1 MI1 ST1 FR1.
     
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzWriteSA.gz_comp_zA.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g, ext) d st).
    { unfold GzWrite_m.gz_comp_x.
      destruct (Z.eqb_spec (gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[GzWrite_m.wr_direct GzWrite_m.gz_comp_tail].
      destruct (Z.eqb_spec (gz_direct g) 0) as [E|_]; [contradiction|].
      cbn -[GzWrite_m.gz_comp_tail]. rewrite AV. reflexivity. }
     
    pose proof WH as (MD & REP & HV & WKC & HIN).
    pose proof WKC as (WK & NI).
    destruct (gzcm_fieldsA gz_defrep gz_infrep m _ p g REP) as (C40 & C64 & C144 & RG & BLK).
    destruct WK as ((MDW & W2 & W8 & DIR & SK & AG & RS & FN & S0 & SN) & WX).
    assert (DR1 : gz_direct g = 1) by lia.
    rewrite AV in C144. rewrite DR1 in C64.
    destruct (gzcm_entryA D T 288 AL RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) PRE REP HIN)
      as (MI & ST & (GL & G16 & G47 & GHI & GIMG) & (RIMG & RSTK) & APT & SHB0 & FPP & (P0 & PB) & HA & LD & HB).
    pose proof (gzcm_chg_of_munchA m m1 288 lo (bv_unsigned sp) ltac:(lia) MU1 WM1) as CHG.
    assert (C64' : rw_cells psegsAS m1 (p + 64) [C4 (Z_to_bv 64 1)]).
    { apply (GzStateP.rw_cells_agree psegsAS m m1 _ _ C64 WM1). intros a Ha. cbn [cells_size csize] in Ha.
      apply (gzcm_heap_keep_chgA m m1 lo (bv_unsigned sp) a ltac:(lia) HA CHG). }
    assert (C144' : rw_cells psegsAS m1 (p + 144) [C4 (Z_to_bv 64 0)]).
    { apply (GzStateP.rw_cells_agree psegsAS m m1 _ _ C144 WM1). intros a Ha. cbn [cells_size csize] in Ha.
      apply (gzcm_heap_keep_chgA m m1 lo (bv_unsigned sp) a ltac:(lia) HA CHG). }
    assert (BLK1 : gz_blkA m1 p).
    { apply (gz_blkA_munch [(bv_unsigned sp - 288, bv_unsigned sp)] m m1 p ltac:(lia)); [| exact BLK | exact MU1].
      intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [lia | exact I]. }
     
    apply (GzCompPfA.gzc_p120A RNG _ p 1 (bv_unsigned sp) m1 F fc);
      [exact RIMG | lia | exact BLK1 | exact FPP | exact C64' | lia | intros E; discriminate E |].
    intros _ y10 y11.
    apply (GzCompPfA.gzc_p152A RNG _ p 0 (bv_unsigned sp) m1 F fc);
      [exact RIMG | lia | exact BLK1 | exact FPP | exact C144' | lia | | intros E; exfalso; exact (E eq_refl)].
    intros _ z10.
    unfold GzCompPfA.gzc_ms1.
    apply (GzCompPfA.gzc_p1708A RNG _ (bv_unsigned sp) m1 F fc); [exact RIMG |].
    apply (GzCompPfA.gzc_epiA RNG _ (bv_unsigned sp) lo m1 F fc j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [exact RIMG | exact RSTK | exact MI1 | exact ST1 | lia | lia | exact FR1 |].
    intros STF.
    rewrite gzcm_wz_unsignedA.
    apply evtF_done.
     
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzWriteSA.gz_c_post_cA,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzWriteSA.gz_w_postA.
    cbv beta iota.
    exists t0, t1, t2, y11, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m1, LBL.
    split; [reflexivity|].
    split; [exact (gzcm_cpost_chgA D T AL RNG m m1 st d LB LBL FK ra sp tp fc lo B _ PRE CHG MI1 STF)|].
    split; [intros x e H; left; exact H|].
    split; [intros x e k H1 H2 H3; exact (LibBlkMapA.bmapA_In _ _ _ _ H3)|].
    assert (HBL : forall k, In k LBL -> 0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= ATOP)
      by (intros k Hk; apply HB; apply in_or_app; right; exact Hk).
    assert (REP1 : repA m1 (Lof d LBL) p g)
      by exact (gzcm_rep_chgA m m1 _ p g LBL lo (bv_unsigned sp) REP HIN HBL HA CHG).
    split.
    { split; [exact MD|]. split; [exact REP1|]. split; [exact HV|]. split; [| exact HIN].
      exact (gzcm_whinv_c_chgA m m1 _ p g lo (bv_unsigned sp) ltac:(lia) PB HA CHG WKC). }
    split; [split; intros b s E; exists s; (split; [exact E| reflexivity])|].
    split.
    { intros (MD' & REP' & HV' & WI' & HIN'). split; [exact MD'|].
      split; [exact (gzcm_rep_chgA m m1 _ p g LBL lo (bv_unsigned sp) REP' HIN' HBL HA CHG)|].
      split; [exact HV'|]. split; [| exact HIN'].
      exact (gzcm_whinv_chgA m m1 _ p g lo (bv_unsigned sp) ltac:(lia) PB HA CHG WI'). }
    split; [lia|].
    split; [intros q E _; exists q; exact E|].
    intros b s k a Hin Hk Ha.
    pose proof (HBL k (LibBlkMapA.bmapA_In _ _ _ _ Hk)) as (K0 & K1 & K2).
    exact (gzcm_heap_keep_chgA m m1 lo (bv_unsigned sp) a ltac:(lia) HA CHG).
  Qed.

   
  Lemma gzcm_implMDA_evtA : forall {A : Type} (RNG : footprint) (c : Monad.M PStateA A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) (ms : machine_state),
    evtF psegsAS RNG P ms -> (forall ms', P ms' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q P ms H K. eapply ZliftSKitF.implMF_evt; [exact H | exact K]. Qed.

   
  Lemma gzcm_evtF_wz_spA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word) (F : bvmap 5 word) (pc : word) (fc : bv 32) (m : mem) r,
    evtF psegsAS RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc fc None m r) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                 x25 x26 x27 x28 x29 x30 x31) F pc fc None m r).
  Proof. intros until r. intros H. rewrite gzcm_wz_unsignedA in H. exact H. Qed.

  

  Lemma gzcm_entry_szA : forall {A : Type} (c : Monad.M PStateA A) (Q : A -> PStateA -> footprint -> machine_state -> Prop)
      (D T : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    288 <= D -> bv_unsigned a0 = p -> gz_whandle_cA m d LBL p g ->
    call_preA D T AL RNG m st d LB LBL FK ra sp tp fc lo B -> gz_size g <> 0 ->
    (forall (m1 : mem) (j : list byte) (y10 y12 : word),
       munch [(bv_unsigned sp - 288, bv_unsigned sp)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
       stk psegsAS m1 lo (bv_unsigned sp - 288) ->
       rw_cells psegsAS m1 (bv_unsigned sp - 288)
         (GzCompPfA.gzc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c st Q
         (GzCompPfA.gzc_ms1 ra (bv_unsigned sp) gp tp t0 t1 t2 s0 s1 p a1 y10 a1 y12 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11
            t3 t4 t5 t6 F GzCompPfA.GZC_120 fc m1)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).
  Proof.
    intros A c Q D T ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m AL RNG st d LB LBL FK p g lo B HD HA0 WH PRE SZ K.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (gzcm_fieldsA gz_defrep gz_infrep m _ p g REP) as (C40 & C64 & C144 & RG & BLK).
    pose proof WK as ((MDW & W2 & W8 & DIR & SK & AG & RS & FN & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & _).
    destruct (gzcm_entryA D T 288 AL RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) PRE REP HIN)
      as (MI & ST & (GL & G16 & G47 & GHI & GIMG) & (RIMG & RSTK) & APT & SHB0 & FPP & (P0 & PB) & HA & LD & HB).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- HA0; symmetry; apply gzcm_wz_unsignedA). subst a0.
    apply (gzcm_implMDA_evtA RNG c st Q
             (fun ms1 => exists (m1 : mem) (j : list byte) (y10 y12 : word),
                ms1 = GzCompPfA.gzc_ms1 ra (bv_unsigned sp) gp tp t0 t1 t2 s0 s1 p a1 y10 a1 y12 a3 a4 a5 a6 a7 s2 s3 s5
                        s8 s11 t3 t4 t5 t6 F GzCompPfA.GZC_120 fc m1
                /\ munch [(bv_unsigned sp - 288, bv_unsigned sp)] m m1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m1
                /\ mem_inv psegsAS m1 /\ stk psegsAS m1 lo (bv_unsigned sp - 288)
                /\ rw_cells psegsAS m1 (bv_unsigned sp - 288)
                     (GzCompPfA.gzc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))).
    - apply gzcm_evtF_wz_spA.
      apply (GzCompPfA.gzc_headA RNG _ p (gz_size g) (bv_unsigned sp) lo m F fc);
        [exact MI | exact ST | lia | exact G16 | exact G47 | exact GHI | exact RIMG | exact RSTK | lia | exact C40 |
         clear - SZW W2 W8; lia | exact SHB0 | exact BLK | exact FPP | exact APT | intros E; contradiction |].
      intros _ m1 j y10 y12 MU1 WM1 MI1 ST1 FR1.
      apply evtF_done. exists m1, j, y10, y12. split; [reflexivity|].
      exact (conj MU1 (conj WM1 (conj MI1 (conj ST1 FR1)))).
    - intros ms' (m1 & j & y10 & y12 & -> & MU1 & WM1 & MI1 & ST1 & FR1).
      exact (K m1 j y10 y12 MU1 WM1 MI1 ST1 FR1).
  Qed.

   
  Lemma gzcm_comp_dirA0A : forall (D T : Z)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush : Z) (ext : list Z) (lo B : Z),
    288 <= D -> bv_unsigned a0 = p -> gz_whandle_cA m d LBL p g ->
    call_preA D T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
    gz_size g <> 0 -> gz_direct g <> 0 -> gz_avail_in g = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (gz_comp_zA g ext flush d) st
      (gz_c_post_cA D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).
  Proof.
    intros D T ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m AL RNG st d LB LBL FK p g flush ext lo B HD HA0 WH PRE SZ DR AV.
    apply (gzcm_entry_szA _ _ D T ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m AL RNG st d LB LBL FK p g lo B HD HA0 WH PRE SZ).
    intros m1 j y10 y12 MU1 WM1 MI1 ST1 FR1.
    exact (gzcm_path_dirA0A D T ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra t0 t1 t2 s0 s1 y10 a1 y12 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6 a1
             F fc m m1 j AL RNG st d LB LBL FK p g flush ext lo B HD WH PRE SZ DR AV MU1 WM1 MI1 ST1 FR1).
  Qed.

End GzipCompEntryA.
