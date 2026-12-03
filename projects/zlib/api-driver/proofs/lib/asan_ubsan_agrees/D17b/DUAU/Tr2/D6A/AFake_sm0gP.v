(*                      (                     ,                    /       ; api r2         , ASAN+UBSAN pin
              , lps         ): D17b/DUAU/Tr2/D6A/AFake_sm0gP.v = relabel_au r14 (                 , TOOLS         ) of the
   placed ASan                                (        , replay 0), the tool's output below this comment, changed ONLY on its 3 GOTREL spellings (below). A piece of SmOcc6a's AU closure
   (stack_malloc_occ6a at the AU instance: SpineA SMALLOC / HSM0 / HSM3, C-SER HSM1).
   REVIEW lines decided: DEC 5: FakeStack layout VALUES (stack_size_log 20: class bases 0x9000 + c * 2^20, spans c * 2^20, their
   shadow / 8 forms, the whole FakeStack's shadow length), the same runtime layout on both pins: kept, one
               row each (the DUA rows' reason);
   GOTREL 3: each .got cell REWRITTEN as its slot by symbol, by meaning (                  ;           ,
                    ): + 0xd40 (the TLS GD descriptor) -> a___asan_stack_malloc_<c>_1, + 0x50 / + 0xb0 /
   + 0xd50 -> DTLS_on_tls_get_addr's slots _1 / _2 / _3; both pins hold the same symbols / values there
   (               ) and addr! elaborates to the same literal, so no statement changes;
   HEX 4: the shadow offset 0x7fff8000 and the shadow end, values: kept, one             row each.
   Complement check (             ;                    over the ASan r2, 11-15 and AU images): 0 hits. LAYOUT-LIT
   (                     ,                 's logic over AddrA / AddrAU): 0 SUSPECT. *)
(* reloc14 37486a070e7d2130a9f76b72e8c20f94 *)
(* mmap-port (A-RT, ASan line,           ): __asan_stack_malloc_0 over the heap representation, for ANY block list.
   AFake_arep.stack_malloc_0_P assumes no live class-0 frame; this is its general form over AFake_sm0g's       loop.
   A free slot (flag 0) is not a live block (AFAKE's last clause), so the taken frame joins the list fresh; when every
   slot is busy, a0 = 0 and only the hint word changed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac InitMem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg RtCells AProto ABase ABytes AMalloc_iface ADepot_iface ARep ALayout AHeapP ARepExt FsKit AFake_iface F_tlsga F_m2s_b AFake_sm0 AFake_sm2 AFake_arep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFake_sm0g.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* a byte the post's cell facts read above the image is a byte of the memory map itself (so it stays mapped) *)
Lemma outside_or_in : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & I & R)]; [|right; exists l, h; split; [right; exact I| exact R]].
  destruct (Z_lt_le_dec x lo) as [L|L]; [left; split; [lia| exact O]|].
  destruct (Z_lt_le_dec x hi) as [H|H]; [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
Qed.

Lemma rwc_some : forall m A cs x, rw_cells asegs m A cs -> A <= x < A + Z.of_nat (cells_size cs) -> AddrAU.img_hi <= x ->
  m (wa x) <> None.
Proof.
  intros m A cs x [[WF [B0 [B1 BR]]] _] Hx Hh.
  assert (L : (Z.to_nat (x - A) < length (cells_bytes cs))%nat) by (rewrite cells_bytes_length by exact WF; lia).
  specialize (BR _ L). rewrite Z2Nat.id in BR by lia. replace (A + (x - A)) with x in BR by lia.
  rewrite mrd_high in BR by (rewrite cells_bytes_length in B1 by exact WF; lia).
  rewrite BR. intros E. apply nth_error_None in E. lia.
Qed.

Lemma stk_some : forall m lo hi x, stk asegs m lo hi -> lo <= x < hi -> AddrAU.img_hi <= x -> m (wa x) <> None.
Proof.
  intros m lo hi x (H0 & H1 & HS) Hx Hh. destruct (HS x Hx) as [_ [b Hb]].
  rewrite mrd_high in Hb by lia. rewrite Hb. discriminate.
Qed.

Section CANSEC1. Context {rc : runConstT}.
Section S.
Variable DI : ADepotIface.
Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop).
Hypothesis HL : ahole_laws (AH DI AQ ASEC).

Definition sm0g_postP (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (st : astate) (LB : list ablock) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (F : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 F) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp) /\ wmono asegs m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ munch [(bv_unsigned sp - 208, bv_unsigned sp); (al_fake L, al_fake L + FAKESZ);
              (shad (al_fake L), shad (al_fake L) + shlen FAKESZ)] m m'
    (* the callers' live fake frames and their shadow are kept (FrameA r8's fk_keep) *)
    /\ (forall a, 0 <= a < 2^64 -> (in_block LB a \/ exists a', in_fake LB a' /\ a = shad a') ->
          m' (Z_to_bv 64 a) = m (Z_to_bv 64 a))
    (* 0 only when every frame of the class is live (the occupancy fact FrameOccA's callers refute) *)
    /\ ((F = 0 /\ AHEAP_P (AH DI AQ ASEC) L RNG st LB m'
         /\ (forall pos, 0 <= pos < fk_nframes 0 -> In (mkABlock (ABFake 0) (fk_frame L 0 pos) (fk_fsize 0)) LB))
        \/ (0 < F /\ F mod 64 = 0 /\ ablk F (F + 64)
            /\ AHEAP_P (AH DI AQ ASEC) L RNG st (mkABlock (ABFake 0) F 64 :: LB) m'
            /\ (exists (j0 j1 j2 : word) (junk : list byte),
                  rw_cells asegs m' F [C8 j0; C8 j1; C8 j2; CB 32 junk; C8 (Z_to_bv 64 (fflag L 0 F))])
            /\ rw_cells asegs m' (shad F) [C8 (Z_to_bv 64 0)])).

(* mmap-port (stack_malloc_run6aPFk,           ): the footprint premise of the stack is the window below sp
   (rng RNG lo (bv_unsigned sp - lo)), so a caller holding only that window can use the walk *)
Theorem stack_malloc_0_gPw : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
  AHEAP_P (AH DI AQ ASEC) L RNG st LB m ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - SM_STACK ->
  bv_unsigned sp <= al_top L ->
  tp = Z_to_bv 64 ATP ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> afake_rng L RNG ->
  evtF asegs RNG (sm0g_postP L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 ASTKMALLOC0) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros AHP MI ST BOT LO SPT TP RSTK RIMG (RF & RSH & RD).
  pose proof AHP as (ALO & ARNG & [X [AR BL]] & HFK). cbn [AH ah_fake] in HFK.
  pose proof HFK as (G & CE & (h0 & h1 & h2 & hs & HNT) & LOG & NGC & DC1 & DC2 & FL & LV).
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). pose proof G5 as (G5s & G5i & G5l). pose proof G7 as (G7s & G7i & G7l).
  unfold sclr, KLS in G5s, G7s. pose proof G7i as G7I. unfold iclr, AIMG_LO in G7I. pose proof atop_range as ATR.
  destruct CE as (REAL & DTVP & DV & DTV1 & BD & CF & VERB & T48).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4). pose proof (alayout_t_lin L ALO) as (TL5 & _).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_stack L ALO) as (SK1 & SK2 & SK3).
  destruct (AREP_cells DI AQ ASEC L st X m AR) as (R2 & R11 & R13 & R14 & R15 & R16 & R24 & R25 & R28 & RR).
  pose proof (relro_word m AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_2 AddrAU.d__ZN11__sanitizer17current_verbosityE RR ltac:(unfold ARELRO_LO; lia) ltac:(unfold ARELRO_HI; lia) ltac:(vm_compute; reflexivity)) as GB0.
  pose proof (relro_word m AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_3 8 RR ltac:(unfold ARELRO_LO; lia) ltac:(unfold ARELRO_HI; lia) ltac:(vm_compute; reflexivity)) as G08.
  assert (DESC : rw_cells asegs m AFSDESC [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]).
  { unfold AFSDESC. apply (proj2 (rw_cells_app asegs m AddrAU.a___asan_stack_malloc_0_1 [C8 (Z_to_bv 64 1)] [C8 (Z_to_bv 64 18446744073709549568)])).
    split; [| cbn]; (apply relro_word; [exact RR| unfold ARELRO_LO; lia| unfold ARELRO_HI; lia| vm_compute; reflexivity]). }
  unfold FAKESZ, KHIGH, AIMG_HI, SM_STACK in *.
  set (h := bv_unsigned h0).
  assert (HB : 0 <= h < 2^64) by (subst h; apply bv_unsigned_in_range).
  assert (SHS : shad (al_fake L) = 0x7fff8000 + (al_fake L) / 8 /\ shlen 11571200 = 1446400).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. split; reflexivity. }
  destruct SHS as [SHS SHL]. rewrite SHL in *.
  (* every slot's cells, from the fake stack's writable regions *)
  assert (SL : sm0_slots m (al_fake L)).
  { intros p Hp.
    assert (SHP : shad (al_fake L + 36864 + p * 64) = 0x7fff8000 + (al_fake L + 36864 + p * 64) / 8)
      by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    split; [apply c1_of_dc; apply (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) _ 1 DC1); lia|].
    split; [apply c8_of_dc; apply (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) _ 8 DC1); lia|].
    split; [apply c8_of_dc; apply (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) _ 8 DC1); lia|].
    apply c8_of_dc. apply (dc_sub m (shad (al_fake L)) 1446400 _ 8 DC2); rewrite ?SHP, ?SHS;
      clear - G1 GL1 G3 Hp ATR; Z.div_mod_to_equations; lia. }
  destruct (c8c8_of_dc m _ T48) as (tb & te & T48').
  assert (HNT' : rw_cells asegs m (al_fake L) [C8 (Z_to_bv 64 h); C8 h1; C8 h2; CB 64 hs]) by (subst h; rewrite Z_to_bv_bv_unsigned; exact HNT).
  pose proof ARNG as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
  clearbody h.
  eapply evtF_mono.
  { eapply (stack_malloc0g_cspec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               FR fc m lo (al_ctx L) (al_t L) (al_dtls L) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ATP (al_fake L) h h1 h2 hs);
      try exact MI; try exact ST; try exact TP; try exact SL; try eassumption; try reflexivity; try (unfold AIMG_HI; lia); try (lazymatch goal with |- 0 < ATP < _ => unfold ATP; lia end).
    all: try (unfold tlsga_cells; split; [exact REAL|]; split; [exact DESC|]; split; [exact DTVP|]; split; [exact DTV1|];
      split; [exact R2|]; split; [exact CF|]; split; [exact GB0|]; split; [exact VERB|]; split; [exact G08|];
      split; [exact DV|]; split; [exact BD|]; exists tb, te; exact T48').
    all: try (eapply rng_sub'; [exact RSTK| lia]).
    all: try (eapply rng_sub'; [exact A3| lia]). }
  cbv beta. intros ms' PO.
  destruct PO as (y0 & y1 & y2 & ya0 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m' & -> & WM & MI' & ST' & PO).
  (* what the runtime may have changed: its stack, the fake stack and the fake stack's shadow *)
  assert (WBIG : forall W, Forall (fun iv => (bv_unsigned sp - 208 <= fst iv /\ snd iv <= bv_unsigned sp)
                                          \/ (al_fake L <= fst iv /\ snd iv <= al_fake L + 11571200)
                                          \/ (shad (al_fake L) <= fst iv /\ snd iv <= shad (al_fake L) + 1446400)) W ->
             munch W m m' ->
             munch [(bv_unsigned sp - 208, bv_unsigned sp); (al_fake L, al_fake L + 11571200);
                    (shad (al_fake L), shad (al_fake L) + 1446400)] m m').
  { intros W HW MUW. eapply munch_weaken; [| exact MUW]. intros y Hy. cbn [outside] in Hy. clear MUW.
    induction HW as [|[lo' hi'] W' Hiv HW' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in Hiv. split; [clear - Hiv Hy; lia| exact IH]. }
  destruct PO as [(i & Hi & BUSY & EA0 & FL0 & MU & HNT2 & FL1 & F24' & F56' & SH') | (EA0 & BUSY & MU & HNT2)].
  - (* a free slot: frame F at pos *)
    remember (Z.land (h + i) 16383) as pos eqn:POS.
    remember (al_fake L + 4096 + pos) as flag eqn:HFLAG.
    remember (al_fake L + 36864 + pos * 64) as F eqn:HFF.
    assert (PB : 0 <= pos < 16384) by (subst pos; change 16383 with (Z.ones 14); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    assert (EFL : flag = fk_flag L 0 pos) by (subst flag; unfold fk_flag, fk_flags; cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.sub]; lia).
    assert (EFR : F = fk_frame L 0 pos) by (subst F; unfold fk_frame, fk_frames, fk_fsize; cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add]; lia).
    assert (EFF : fflag L 0 F = flag) by (rewrite EFR, fflag_frame, <- EFL by lia; reflexivity).
    assert (SHF : shad F = 0x7fff8000 + F / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHB : shad (al_fake L) + 4608 + 8 * pos = shad F /\ shad F + 8 <= shad (al_fake L) + 1446400 /\ shad F + 8 <= 0x10007fff8000).
    { rewrite SHF, SHS. subst F. clear - G1 GL1 G3 PB ATR. Z.div_mod_to_equations. lia. }
    destruct SHB as (SB1 & SB2 & SB3).
    assert (SHD : shad F + 8 <= al_fake L \/ al_fake L + 11571200 <= shad F).
    { pose proof G2 as G2c. unfold ablk, AIMG_HI, KLS in G2c. rewrite SHF. subst F. clear - G2c G3 PB ATR. lia. }
    assert (F64 : F mod 64 = 0) by (rewrite EFR; apply fk_frame_al64; [exact G1| lia]).
    (* the slot was free, so its frame is not a live block *)
    assert (FLM : m (wa flag) = Some (Z_to_bv 8 0)) by (apply (rw_C1_high m flag _ FL0); lia).
    assert (NOTIN : ~ In (mkABlock (ABFake 0) F 64) LB).
    { intros Hin. destruct (LV 0 F 64 Hin) as (_ & _ & pos' & Hp' & HF' & B1).
      assert (pos' = pos) as ->.
      { rewrite EFR in HF'. unfold fk_frame, fk_fsize in HF'. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add] in HF'. lia. }
      rewrite <- EFL, FLM in B1. assert (E01 : Z_to_bv 8 0 = Z_to_bv 8 1) by congruence. apply (f_equal bv_unsigned) in E01. vm_compute in E01. discriminate. }
    assert (OUT : forall a, 0 <= a < 2^64 ->
              ~ (bv_unsigned sp - 208 <= a < bv_unsigned sp) -> ~ ((al_fake L) <= a < (al_fake L) + 8) -> a <> flag ->
              ~ (F + 24 <= a < F + 32) -> ~ (F + 56 <= a < F + 64) -> ~ (2147450880 + F / 8 <= a < 2147450880 + F / 8 + 8) ->
              m' (wa a) = m (wa a)).
    { intros a Ha N1 N2 N3 N4 N5 N6. apply MU. rewrite wa_unsigned by lia. unfold sm0_W. rewrite SHF. cbn [outside]. repeat split; lia. }
    assert (MU' : munch [(bv_unsigned sp - 208, bv_unsigned sp); (al_fake L, al_fake L + 8); (flag, flag + 1); (F + 24, F + 32);
                         (F + 56, F + 64); (2147450880 + F / 8, 2147450880 + F / 8 + 8)] m m').
    { unfold sm0_W in MU. rewrite SHF in MU. exact MU. }
    Local Ltac xport H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; lia].
    Local Ltac xportk H MU WM K := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; first [K; lia | lia]].
    assert (AR' : AREP (AH DI AQ ASEC) L st X m').
    { eapply (arep_ext_sm0 DI AQ ASEC HL L st X m m' (bv_unsigned sp) (al_fake L) flag F ALO AR MU' WM); first [reflexivity | lia]. }
    assert (HFK' : AFAKE L (mkABlock (ABFake 0) F 64 :: LB) m').
    { split; [exact G|]. split.
      { unfold afake_cells. split; [xport REAL MU' WM|]. split; [xport DTVP MU' WM|]. split; [xport DV MU' WM|]. split; [xport DTV1 MU' WM|].
        split; [xportk BD MU' WM ltac:(clear -G5s G6 G9 G3 GL1 BOT LO SPT HFLAG HFF PB SHF SB1 SB3 SHD ATR)|]. split; [xport CF MU' WM|]. split; [xport VERB MU' WM|]. eapply dc_at_any2; [exact T48| exact WM| clear -G7I; lia]. }
      split; [exists (Z_to_bv 64 (h + i + 1)), h1, h2, hs; exact HNT2|].
      split; [xportk LOG MU' WM ltac:(clear -G3 GL1 BOT LO SPT HFLAG HFF PB SHF SHD ATR)|]. split; [xportk NGC MU' WM ltac:(clear -G3 GL1 BOT LO SPT HFLAG HFF PB SHF SHD ATR)|].
      split; [eapply dc_at_any; [exact DC1| exact WM| lia]|].
      split; [eapply dc_at_any; [exact DC2| exact WM| lia]|].
      split.
      - intros c pos' b Hc Hp Hb NZ.
        destruct (Z.eq_dec c 0) as [->|NC]; [destruct (Z.eq_dec pos' pos) as [->|NP]|].
        + left. rewrite <- EFR. unfold fk_fsize. reflexivity.
        + right. pose proof (fk_flags_disjoint L 0 pos' 0 pos Hc Hp Hc ltac:(unfold fk_nframes; cbn; lia) ltac:(congruence)) as NE.
          rewrite <- EFL in NE. pose proof (fk_flag_range L 0 pos' Hc Hp) as FRG.
          rewrite OUT in Hb by (first [clear -FRG NE Hb G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). eapply FL; eauto.
        + right. pose proof (fk_flags_disjoint L c pos' 0 pos Hc Hp ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia) ltac:(congruence)) as NE.
          rewrite <- EFL in NE. pose proof (fk_flag_range L c pos' Hc Hp) as FRG.
          rewrite OUT in Hb by (first [clear -FRG NE Hb G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). eapply FL; eauto.
      - intros c F' n' [E|Hin].
        + injection E as <- <- <-. split; [unfold FK_NCLS; lia|]. split; [reflexivity|].
          exists pos. split; [unfold fk_nframes; cbn; lia|]. split; [exact EFR|].
          rewrite <- EFL. try rewrite <- HFLAG in FL1. apply (rw_C1_high m' flag _ FL1). lia.
        + destruct (LV c F' n' Hin) as (Hc & Hn & pos' & Hp & HF' & B1).
          split; [exact Hc|]. split; [exact Hn|]. exists pos'. split; [exact Hp|]. split; [exact HF'|].
          assert (NE : fk_flag L c pos' <> flag).
          { rewrite EFL. apply (fk_flags_disjoint L c pos' 0 pos Hc Hp ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia)).
            intros E. injection E as -> ->. apply NOTIN. rewrite EFR, <- HF'. rewrite Hn in Hin. unfold fk_fsize in Hin.
            cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add] in Hin. exact Hin. }
          pose proof (fk_flag_range L c pos' Hc Hp) as FRG. rewrite OUT by (first [clear -FRG NE G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). exact B1. }
    assert (BL' : ablocks L st X (mkABlock (ABFake 0) F 64 :: LB)).
    { destruct BL as (B1 & B2 & B3 & B4). split; [|split; [|split]].
      - intros p A n [E|Hin]; [discriminate| exact (B1 p A n Hin)].
      - intros c A n [E|Hin]; [| exact (B2 c A n Hin)]. injection E as <- <- <-. unfold FAKESZ in *; lia.
      - cbn. exact B3.
      - constructor; [exact NOTIN| exact B4]. }
    (* the callers' live fake frames lie in the frame area, apart from the new frame; their shadow lies in the shadow
       band, apart from every write *)
    assert (LIVE : forall z, in_fake LB z -> al_fake L + 36864 <= z < al_fake L + 11571200 /\ ~ (F <= z < F + 64)).
    { intros z (c' & FA & fn & Hin & Hr).
      pose proof (afake_lb L LB m c' FA fn HFK Hin) as (Hc' & Hn' & Np' & _ & X1 & X2 & _ & _ & pos' & Hp' & HF' & _).
      assert (NEQ : (c', pos') <> (0, pos)).
      { intros E; injection E as -> ->. apply NOTIN. rewrite EFR, <- HF'. rewrite Hn' in Hin. unfold fk_fsize in Hin.
        change (2 ^ (6 + 0)) with 64 in Hin. exact Hin. }
      pose proof (fk_frames_disjoint L c' pos' 0 pos Hc' Hp' ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia) NEQ) as DJ.
      rewrite <- HF', <- EFR, <- Hn' in DJ. change (fk_fsize 0) with 64 in DJ. unfold FAKESZ in *. clear - X1 X2 Hr DJ. lia. }
    assert (G2c : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= al_fake L /\ al_fake L + 11571200 <= 2147446784) \/
                  (17594333495296 <= al_fake L /\ al_fake L + 11571200 <= ATOP)) by (pose proof G2 as G2c; unfold ablk, KLS in G2c; exact G2c).
    assert (LIVEB : forall z, in_block LB z ->
              z < ATOP /\ (z < al_fake L \/ al_fake L + 36864 <= z) /\ ~ (F <= z < F + 64) /\
              (z < 2147446784 \/ 17594333495296 <= z)).
    { intros z (b & Hin & Hr). destruct b as [[p|c'] A' n']; cbn [ab_addr ab_size] in Hr.
      - pose proof (AHEAP_P_hb_range _ L RNG st LB m p A' n' AHP Hin) as (Q1 & Q2 & Q3 & Q4).
        pose proof (AHEAP_P_hb_fake _ L RNG st LB m p A' n' AHP Hin) as D.
        unfold ablk, AIMG_HI, KLS in Q1. clear - Q1 Q2 Q3 D Hr HFF PB G3. lia.
      - destruct (LIVE z (ex_intro _ c' (ex_intro _ A' (ex_intro _ n' (conj Hin Hr))))) as [L1 L2].
        clear - L1 L2 G2c G3. lia. }
    assert (FKK : forall a, 0 <= a < 2^64 -> (in_block LB a \/ exists a', in_fake LB a' /\ a = shad a') ->
                    m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
    { intros a Ha Hf. change (Z_to_bv 64 a) with (wa a).
      assert (F8 : 0 <= F / 8) by (apply Z.div_pos; lia).
      assert (SFH : 2147450880 + F / 8 + 8 <= 17594333495296) by (clear - HFF PB G3 ATR; Z.div_mod_to_equations; lia).
      destruct Hf as [IF | (a' & IF & ->)].
      - destruct (LIVEB a IF) as (L1 & L2 & L3 & L4).
        remember (F / 8) as f8 eqn:EF8.
        apply OUT; clear - Ha L1 L2 L3 L4 G3 BOT LO HFLAG HFF PB F8 SFH ATR; lia.
      - destruct (LIVE a' IF) as [L1 L2].
        assert (QA8 : 0 <= a' / 8) by (apply Z.div_pos; lia).
        assert (SHA : shad a' = 2147450880 + a' / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        assert (SAB : 2147450880 + a' / 8 + 1 <= 2147450880 + F / 8 \/ 2147450880 + F / 8 + 8 <= 2147450880 + a' / 8).
        { clear - L2 F64 L1. Z.div_mod_to_equations. lia. }
        assert (SAT : 2147450880 + a' / 8 < 17594333495296) by (clear - L1 G3 ATR; Z.div_mod_to_equations; lia).
        rewrite SHA in Ha |- *.
        remember (F / 8) as f8 eqn:EF8. remember (a' / 8) as q eqn:EQ.
        apply OUT; clear - Ha L1 L2 G2c G3 BOT LO HFLAG HFF PB F8 SFH ATR QA8 SAB SAT; lia. }
    unfold sm0g_postP. exists F, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m'.
    split; [rewrite EA0; try rewrite <- POS; try rewrite <- HFF; reflexivity|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact WM|].
    split.
    { intros x Hx. lazymatch type of MU' with munch ?W _ _ => destruct (outside_or_in W (bv_unsigned x)) as [O|(l & hh & IN & R)] end; [rewrite (MU' x O); exact Hx|].
      pose proof (bv_unsigned_in_range 64 x) as XR.
      rewrite <- (Z_to_bv_bv_unsigned x). change (Z_to_bv 64 (bv_unsigned x)) with (wa (bv_unsigned x)).
      rewrite SHF in SH'.
      cbn [In] in IN. destruct IN as [E|[E|[E|[E|[E|[E|[]]]]]]]; injection E as <- <-.
      - eapply stk_some; [exact ST' | lia | lia].
      - eapply rwc_some; [exact HNT2 | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
      - eapply rwc_some; [exact FL1 | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
      - eapply rwc_some; [exact F24' | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
      - eapply rwc_some; [exact F56' | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
      - eapply rwc_some; [exact SH' | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia]. }
    split.
    { eapply WBIG; [| exact MU'].
      apply Forall_cons; [cbn [fst snd]; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; right; rewrite <- SHF; lia|].
      apply Forall_nil. }
    split; [exact FKK|].
    right. split; [lia|]. split; [exact F64|]. split; [eapply ablk_sub; [exact G2| clear - HFF PB; lia| clear - HFF PB; lia]|].
    split; [split; [exact ALO|]; split; [exact ARNG|]; split; [exists X; split; [exact AR'| exact BL']|]; cbn [AH ah_fake]; exact HFK'|].
    split.
    { (* the frame's words, as AFake_arep.stack_malloc_0_P builds them *)
      pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) F 24 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as DJ0.
      pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) (F + 32) 24 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as DJ1.
      pose proof (dc_at_any m m' F 24 DJ0 WM ltac:(lia)) as DJ0'.
      pose proof (dc_at_any m m' (F + 32) 24 DJ1 WM ltac:(lia)) as DJ1'.
      destruct (dc_take m' F 24 8 DJ0' ltac:(lia)) as [DW0 DW12]. replace (24 - 8) with 16 in DW12 by reflexivity.
      destruct (c8_of_dc m' F DW0) as [j0 J0]. destruct (c8c8_of_dc m' (F + 8) DW12) as (j1 & j2 & J12).
      destruct DJ1' as [junk1 J1]. change (Z.to_nat 24) with 24%nat in J1.
      assert (LJ : length junk1 = 24%nat) by (destruct J1 as [[[WF _] _] _]; cbn in WF; lia).
      exists j0, j1, j2, (le8 sp ++ junk1).
      rewrite EFF.
      apply (proj2 (rw_cells_app asegs m' F [C8 j0] _)). split; [exact J0|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app asegs m' (F + Z.of_nat 8) [C8 j1; C8 j2] _)). split; [replace (F + Z.of_nat 8) with (F + 8) by lia; exact J12|].
      cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app asegs m' (F + Z.of_nat 8 + Z.of_nat 16) [CB 32 (le8 sp ++ junk1)] _)). split.
      - replace (F + Z.of_nat 8 + Z.of_nat 16) with (F + 24) by lia.
        eapply rw_cells_recast; [apply (proj2 (rw_cells_app asegs m' (F + 24) [C8 sp] [CB 24 junk1])); split; [exact F24'|];
          cbn [cells_size csize Nat.add]; replace (F + 24 + Z.of_nat 8) with (F + 32) by lia; exact J1 | | |].
        + cbn [cells_wf cell_wf]. rewrite length_app, length_le8, LJ. split; [reflexivity| exact I].
        + cbn [cells_bytes cbytes app]. rewrite <- app_assoc. cbn [app]. rewrite !app_nil_r. reflexivity.
        + reflexivity.
      - cbn [cells_size csize Nat.add]. replace (F + Z.of_nat 8 + Z.of_nat 16 + Z.of_nat 32) with (F + 56) by lia. exact F56'. }
    exact SH'.
  - (* every slot busy: only the hint word and the runtime's stack changed *)
    assert (OUT : forall a, 0 <= a < 2^64 -> ~ (bv_unsigned sp - 208 <= a < bv_unsigned sp) -> ~ ((al_fake L) <= a < (al_fake L) + 8) ->
              m' (wa a) = m (wa a)).
    { intros a Ha N1 N2. apply MU. rewrite wa_unsigned by lia. cbn [outside]. repeat split; lia. }
    Local Ltac xport0 H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; lia].
    assert (AR' : AREP (AH DI AQ ASEC) L st X m').
    { eapply (AREP_frame_ext' DI AQ ASEC HL L st X m m' _ ALO AR MU WM). atop_facts.
      repeat (constructor; [cbn [fst snd]; intros _ |]); [right; right; lia| left; lia| constructor]. }
    assert (HFK' : AFAKE L LB m').
    { split; [exact G|]. split.
      { unfold afake_cells. split; [xport0 REAL MU WM|]. split; [xport0 DTVP MU WM|]. split; [xport0 DV MU WM|]. split; [xport0 DTV1 MU WM|].
        split; [eapply rw_cells_transport; [exact BD| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear -G5s G6 G9 G3 GL1 BOT LO SPT ATR; lia]|].
        split; [xport0 CF MU WM|]. split; [xport0 VERB MU WM|]. eapply dc_at_any2; [exact T48| exact WM| clear -G7I; lia]. }
      split; [exists (Z_to_bv 64 (h + 16384)), h1, h2, hs; exact HNT2|].
      split; [xport0 LOG MU WM|]. split; [xport0 NGC MU WM|].
      split; [eapply dc_at_any; [exact DC1| exact WM| lia]|].
      split; [eapply dc_at_any; [exact DC2| exact WM| lia]|].
      split.
      - intros c pos' b Hc Hp Hb NZ. pose proof (fk_flag_range L c pos' Hc Hp) as FRG.
        rewrite OUT in Hb by (unfold FAKESZ in *; lia). eapply FL; eauto.
      - intros c F' n' Hin. destruct (LV c F' n' Hin) as (Hc & Hn & pos' & Hp & HF' & B1).
        split; [exact Hc|]. split; [exact Hn|]. exists pos'. split; [exact Hp|]. split; [exact HF'|].
        pose proof (fk_flag_range L c pos' Hc Hp) as FRG. rewrite OUT by (unfold FAKESZ in *; lia). exact B1. }
    assert (G2c : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= al_fake L /\ al_fake L + 11571200 <= 2147446784) \/
                  (17594333495296 <= al_fake L /\ al_fake L + 11571200 <= ATOP)) by (pose proof G2 as G2c; unfold ablk, KLS in G2c; exact G2c).
    assert (FKK : forall a, 0 <= a < 2^64 -> (in_block LB a \/ exists a', in_fake LB a' /\ a = shad a') ->
                    m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
    { intros a Ha Hf. change (Z_to_bv 64 a) with (wa a).
      assert (LIVE0 : forall z, in_fake LB z -> al_fake L + 36864 <= z < al_fake L + 11571200).
      { intros z (c' & FA & fn & Hin & Hr). pose proof (afake_lb L LB m c' FA fn HFK Hin) as (_ & _ & _ & _ & X1 & X2 & _).
        unfold FAKESZ in *. lia. }
      destruct Hf as [IF | (a' & IF & ->)].
      - destruct IF as (b & Hin & Hr). destruct b as [[p|c'] A' n']; cbn [ab_addr ab_size] in Hr.
        + pose proof (AHEAP_P_hb_range _ L RNG st LB m p A' n' AHP Hin) as (Q1 & Q2 & Q3 & Q4).
          pose proof (AHEAP_P_hb_fake _ L RNG st LB m p A' n' AHP Hin) as D.
          apply OUT; clear - Ha Q3 D Hr G3 BOT LO ATR; lia.
        + pose proof (LIVE0 a (ex_intro _ c' (ex_intro _ A' (ex_intro _ n' (conj Hin Hr))))) as L1.
          apply OUT; clear - Ha L1 G3 BOT LO ATR; lia.
      - pose proof (LIVE0 a' IF) as L1.
        assert (QA8 : 0 <= a' / 8) by (apply Z.div_pos; lia).
        assert (SHA : shad a' = 2147450880 + a' / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        assert (SAT : 2147450880 + a' / 8 < 17594333495296) by (clear - L1 G3 ATR; Z.div_mod_to_equations; lia).
        rewrite SHA in Ha |- *. remember (a' / 8) as q eqn:EQ.
        apply OUT; clear - Ha L1 G2c G3 BOT LO ATR QA8 SAT; lia. }
    unfold sm0g_postP. exists 0, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m'.
    split; [rewrite EA0; reflexivity|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact WM|].
    split.
    { intros x Hx. lazymatch type of MU with munch ?W _ _ => destruct (outside_or_in W (bv_unsigned x)) as [O|(l & hh & IN & R)] end; [rewrite (MU x O); exact Hx|].
      pose proof (bv_unsigned_in_range 64 x) as XR.
      rewrite <- (Z_to_bv_bv_unsigned x). change (Z_to_bv 64 (bv_unsigned x)) with (wa (bv_unsigned x)).
      cbn [In] in IN. destruct IN as [E|[E|[]]]; injection E as <- <-.
      - eapply stk_some; [exact ST' | lia | lia].
      - eapply rwc_some; [exact HNT2 | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia]. }
    split; [eapply WBIG; [| exact MU];
            apply Forall_cons; [cbn [fst snd]; left; lia|]; apply Forall_cons; [cbn [fst snd]; right; left; lia|];
            apply Forall_nil|].
    split; [exact FKK|]. left. split; [reflexivity|].
    split.
    { split; [exact ALO|]. split; [exact ARNG|]. split; [exists X; split; [exact AR'| exact BL]|]. cbn [AH ah_fake]. exact HFK'. }
    (* every slot busy:       j = (pos - h) mod N reads slot pos, whose flag is nonzero, so its frame is live *)
    intros pos Hp. unfold fk_nframes in Hp. change (2 ^ (14 - 0)) with 16384 in Hp.
    pose proof (Z.mod_pos_bound (pos - h) 16384 ltac:(lia)) as JB.
    destruct (BUSY ((pos - h) mod 16384) JB) as (b & Hb & NZ).
    assert (EP : Z.land (h + (pos - h) mod 16384) 16383 = pos).
    { change 16383 with (Z.ones 14). rewrite Z.land_ones by lia. change (2 ^ 14) with 16384.
      rewrite Z.add_mod_idemp_r by lia. replace (h + (pos - h)) with pos by lia. apply Z.mod_small. lia. }
    rewrite EP in Hb.
    apply (FL 0 pos b); [unfold FK_NCLS; lia | unfold fk_nframes; change (2 ^ (14 - 0)) with 16384; lia | | exact NZ].
    replace (fk_flag L 0 pos) with (al_fake L + 4096 + pos)
      by (unfold fk_flag, fk_flags; change (32768 - 2 ^ (15 - 0)) with 0; lia).
    exact Hb.
Qed.

(* the walk theorem as first stated: the whole stack above lo in the footprint (the window below sp is what
   stack_malloc_0_gPw uses) *)
Corollary stack_malloc_0_gP : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
  AHEAP_P (AH DI AQ ASEC) L RNG st LB m ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - SM_STACK ->
  bv_unsigned sp <= al_top L ->
  tp = Z_to_bv 64 ATP ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> afake_rng L RNG ->
  evtF asegs RNG (sm0g_postP L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 ASTKMALLOC0) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros AHP MI ST BOT LO SPT TP RSTK RIMG RF.
  apply stack_malloc_0_gPw; try assumption. eapply rng_sub'; [exact RSTK| lia].
Qed.

End S.
End CANSEC1.
