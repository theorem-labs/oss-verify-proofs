(*         (ZD2_P, deflateSetDictionary,           ): the P twin of                    setdict's E1 body on the P
   image (D6P/SetDict6pD.sd_body) as a walk step, + 0x1ac .. + 0x48, on ZdRepP's srep_at. The E1 state is the srep
   twin with the call's stream for the dictionary's tail (the driver's avail_out: avo), the gzhead pointer (gzo), and
   ins_h / match_start taken mod 2^32 (nm); ye_rel moves the model's loops across the three. Out
   (ZdSetDictP1.sd_post_srep): srep_at of the model's tail (sdf), memory changed only in the stream's intervals and the
   free stack, the callee-saved registers kept (s6 too: P's body never touches it), a3 = Z_OK. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP U2Kit.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel FillWinMem SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p Callee6p FillWin6Ap SetDict6pD CalleeKits6p Memset6_runp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdBrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictBrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdDeflRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatSim StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull BridgeKit.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
Module OS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrP.d_static_l_desc.
#[local] Abbreviation SD := AddrP.d_static_d_desc.
#[local] Abbreviation SB := AddrP.d_static_bl_desc.
#[local] Abbreviation sdf := SetDict6pD.sdf.

(** the E1 entry state's fill_window invariant, from the twin's sizes / invariant / bytes: lookahead and wrap 0, the
    dictionary's tail as the input, ins_h / match_start below 2^32, prev / head entries 16-bit *)
Lemma fw_wf_entry : forall X1 S p gh (dict : list Z) cap z1 a b,
  ZdRepP.dsizesP X1 -> ZdRepP.dsk_inv X1 S p -> ZdRepP.dsk_bytes X1 ->
  ds_lookahead X1 = 0 -> ds_wrap X1 = 0 ->
  (forall i, 0 <= i < ds_w_size X1 -> 0 <= arr_get (ds_prev X1) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X1 -> 0 <= arr_get (ds_head X1) i < 65536) ->
  0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> 0 <= zs_total_in z1 < 2 ^ 64 ->
  Forall (fun x => 0 <= x < 256) dict -> zlength dict < 2 ^ 32 ->
  fw_wf (ds_w_size X1) (ds_hash_size X1) (nm (set_strm (set_gzhead X1 gh) (cstrm_of_call (mkZCall dict cap z1))) a b).
Proof.
  intros X1 S p gh dict cap z1 a b DZ DI BY L0 W0 PB HB Ha Hb TI DB DL.
  destruct DZ as (WB & HBr & EWS & EWM & EHS & EHM & EHSH & _ & EWIN & LW & LP & LH & _ & _).
  destruct DI as (_ & _ & _ & _ & _ & _ & SS0 & _ & SSW & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW & INS).
  destruct BY as (WBy & _).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits X1 <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits X1 <= 2 ^ 16) by (split; apply Z.pow_le_mono_r; lia).
  assert (WS : 512 <= ds_w_size X1 <= 32768) by (rewrite EWS; clear - P9; lia).
  assert (HS : 1 <= ds_hash_size X1 <= 65536) by (rewrite EHS; clear - P8; lia).
  pose proof (zlength_nonneg dict) as DL0.
  constructor.
  - reflexivity.
  - exact WS.
  - exact LW.
  - exact EWIN.
  - exact LP.
  - exact EWM.
  - reflexivity.
  - exact HS.
  - exact LH.
  - exact EHM.
  - change (0 <= ds_hash_shift X1 < 32). rewrite EHSH. clear - HBr.
    split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia.
  - exact INS.
  - change (0 <= ds_lookahead X1). clear - L0. lia.
  - change (ds_strstart X1 + ds_lookahead X1 <= 2 * ds_w_size X1). clear - SSW EWIN L0. lia.
  - exact Hb.
  - exact Ha.
  - change (0 <= ds_high_water X1 < 2 ^ 64). clear - HW EWIN WS. lia.
  - change (0 <= 0). lia.
  - change (0 <= zlength dict < 2 ^ 32). clear - DL DL0. lia.
  - change (0 + zlength dict <= arr_len (arr_of_list dict)). rewrite arr_len_of_list. lia.
  - exact TI.
  - change (0 <= ds_wrap X1 <= 2). clear - W0. lia.
  - intros H. change (ds_wrap X1 = 1) in H. clear - W0 H. lia.
  - intros H. change (ds_wrap X1 = 2) in H. clear - W0 H. lia.
  - intros i Hi. apply WBy. rewrite LW. exact Hi.
  - exact PB.
  - exact HB.
  - intros i Hi. change (0 <= i < arr_len (arr_of_list dict)) in Hi. rewrite arr_len_of_list in Hi.
    change (0 <= arr_get (arr_of_list dict) i < 256). rewrite (arr_get_of_list dict i Hi).
    rewrite Forall_forall in DB. apply DB. apply nth_In. unfold zlength in Hi. lia.
Qed.

(** the model's fill_window and setdict_outer on the E1 entry state, as the model's (on the twin with the dictionary's
    stream) through avo / gzo / nm *)
Lemma ye_rel : forall X1 gh cap z1 (dict : list Z), 0 <= ds_hash_shift X1 ->
  exists a2 b2,
    setdict_outer (Z.to_nat (zlength dict + 2))
      (fill_window (nm (set_strm (set_gzhead X1 gh) (cstrm_of_call (mkZCall dict cap z1)))
                       (ds_ins_h X1 mod 2 ^ 32) (ds_match_start X1 mod 2 ^ 32)))
    = nm (avo (gzo (setdict_outer (Z.to_nat (zlength dict + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall dict 0 z1)))))
                   gh) cap) a2 b2
    /\ C32 a2 (ds_ins_h (setdict_outer (Z.to_nat (zlength dict + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall dict 0 z1))))))
    /\ C32 b2 (ds_match_start (setdict_outer (Z.to_nat (zlength dict + 2))
                                 (fill_window (set_strm X1 (cstrm_of_call (mkZCall dict 0 z1)))))).
Proof.
  intros X1 gh cap z1 dict HS.
  set (N := Z.to_nat (zlength dict + 2)).
  set (Xm := set_strm X1 (cstrm_of_call (mkZCall dict 0 z1))).
  change (set_strm (set_gzhead X1 gh) (cstrm_of_call (mkZCall dict cap z1))) with (avo (gzo Xm gh) cap).
  assert (Ca0 : C32 (ds_ins_h X1 mod 2 ^ 32) (ds_ins_h (avo (gzo Xm gh) cap))).
  { unfold C32. change (ds_ins_h X1 mod 2 ^ 32 mod 2 ^ 32 = ds_ins_h X1 mod 2 ^ 32). apply Z.mod_mod. lia. }
  assert (Cb0 : C32 (ds_match_start X1 mod 2 ^ 32) (ds_match_start (avo (gzo Xm gh) cap))).
  { unfold C32. change (ds_match_start X1 mod 2 ^ 32 mod 2 ^ 32 = ds_match_start X1 mod 2 ^ 32). apply Z.mod_mod. lia. }
  destruct (nm_fill_window (avo (gzo Xm gh) cap) (ds_ins_h X1 mod 2 ^ 32) (ds_match_start X1 mod 2 ^ 32) HS Ca0 Cb0)
    as (a1 & b1 & E1 & Ca1 & Cb1 & Hs1).
  rewrite avo_fill_window, gzo_fill_window in Ca1, Cb1, Hs1.
  assert (HS1 : 0 <= ds_hash_shift (avo (gzo (fill_window Xm) gh) cap)) by (rewrite Hs1; exact HS).
  destruct (nm_setdict_outer N (avo (gzo (fill_window Xm) gh) cap) a1 b1 HS1 Ca1 Cb1) as (a2 & b2 & E2 & Ca2 & Cb2).
  rewrite avo_setdict_outer, gzo_setdict_outer in Ca2, Cb2.
  exists a2, b2.
  rewrite E1, avo_fill_window, gzo_fill_window, E2, avo_setdict_outer, gzo_setdict_outer.
  split; [reflexivity | split; [exact Ca2 | exact Cb2]].
Qed.

Lemma wr64 : forall x : word, 0 <= bv_unsigned x < 2 ^ 64.
Proof. intros x. pose proof (bv_unsigned_in_range _ x) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64 in R. exact R. Qed.

Lemma c32_bv : forall w, C32 (bv_unsigned (Z_to_bv 64 w)) w.
Proof.
  intros w. unfold C32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity | lia | lia | exists (2 ^ 32); reflexivity].
Qed.

(** the registers the E1 body keeps: all but body_clob (ra, s6 at zlib 1.4, and the caller-saved) *)
Lemma keep_sdb_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                            y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word,
  (forall r : reg, SymEx2Tac.reg_in r SetDict6pD.body_clob = false ->
     OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) r
     = OP.getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) r) ->
  y2 = x2 /\ y3 = x3 /\ y4 = x4 /\ y8 = x8 /\ y9 = x9 /\ y18 = x18 /\ y19 = x19 /\ y20 = x20
  /\ y21 = x21 /\ y23 = x23 /\ y24 = x24 /\ y25 = x25 /\ y26 = x26 /\ y27 = x27.
Proof.
  intros. repeat split;
  [ exact (H (Z_to_bv 5 2) eq_refl) | exact (H (Z_to_bv 5 3) eq_refl) | exact (H (Z_to_bv 5 4) eq_refl)
  | exact (H (Z_to_bv 5 8) eq_refl) | exact (H (Z_to_bv 5 9) eq_refl)
  | exact (H (Z_to_bv 5 18) eq_refl) | exact (H (Z_to_bv 5 19) eq_refl) | exact (H (Z_to_bv 5 20) eq_refl)
  | exact (H (Z_to_bv 5 21) eq_refl) | exact (H (Z_to_bv 5 23) eq_refl) | exact (H (Z_to_bv 5 24) eq_refl) | exact (H (Z_to_bv 5 25) eq_refl)
  | exact (H (Z_to_bv 5 26) eq_refl) | exact (H (Z_to_bv 5 27) eq_refl) ].
Qed.

Section Env.
Context {rc : runConstT}.

(** + 0x158 (the call of fill_window, a0 = s0 = s; zlib 1.4's registers: s1 = the saved avail_in, s2 = the saved
    next_in, s3 = wrap, s4 = &s->insert, s5 = strm) .. + 0x4c (the epilogue) with a3 = Z_OK, on srep_at of the state
    after the walk's stores: the twin [X1] with wrap 0 and lookahead 0, the stream's cursors naming the dictionary's
    tail [dict] *)
Lemma sd_body_evt : forall (F : bvmap 5 word) (fc : bv 32) (m : mem) L HA pv z1 X1 S p gh (dict : list Z) inp lo spf
    cap outp (ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 ni s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (ai w : Z),
  ZdRepP.srep_at m L HA pv z1 X1 S p gh ->
  mem_inv psegs m -> stk psegs m lo spf -> lo + 528 <= spf -> ATOP <= lo ->
  ZdStmt2DP.stk_apart L pv X1 lo (Z_to_bv 64 (spf + 64)) ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  0 < inp -> inp + zlength dict <= lo ->
  (forall a, inp - 1 <= a < inp + zlength dict -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks X1) a) ->
  spf + 64 <= 2^63 -> pv + 112 <= 2^63 ->
  ZdStmt2DP.zs_cursors m pv inp (zlength dict) outp cap ->
  bytes_at psegs m inp (Stdio.to_bytes dict) -> Forall (fun x => 0 <= x < 256) dict -> zlength dict < 2^32 ->
  ds_wrap X1 = 0 -> ds_lookahead X1 = 0 ->
  (forall i, 0 <= i < ds_w_size X1 -> 0 <= arr_get (ds_prev X1) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X1 -> 0 <= arr_get (ds_head X1) i < 65536) ->
  -2 <= w <= 2 ->
  let Y := setdict_outer (Z.to_nat (zlength dict + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall dict 0 z1)))) in
  evt psegs
    (fun ms' => exists (x1 t0' t1' t2' a0' a1' a2' a4' a5' a6' a7' x22 t3' t4' t5' t6' : word) (m' : mem),
       ms' = MS (mkR x1 (Z_to_bv 64 spf) gp tp t0' t1' t2' (Z_to_bv 64 S) (Z_to_bv 64 ai) a0' a1' a2' (Z_to_bv 64 0)
                     a4' a5' a6' a7' ni (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 pv) x22 s7 s8 s9 s10 s11
                     t3' t4' t5' t6')
                F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x4c))) fc None m' (seg_rom psegs)
       /\ munch (ZdStmt2DP.strm_ivls L pv X1 ++ [(lo, spf)]) m m'
       /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo spf
       /\ ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead X1)) S p gh)
    (MS (mkR ra (Z_to_bv 64 spf) gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 ai) (Z_to_bv 64 S) (Z_to_bv 64 inp) a2
             a3 a4 a5 a6 a7 ni (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 pv) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x158))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m L HA pv z1 X1 S p gh dict inp lo spf cap outp ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 ni s6 s7 s8 s9 s10
         s11 t3 t4 t5 t6 ai w SA MI ST SPL ATL SAP PVI I0 IL IAP SP47 PV47 CUR BI DB DL W0 L0 PB HB WRg Y.
  destruct (zr6p_of_srep_at m L HA pv z1 X1 S p gh dict inp outp cap SA CUR BI) as (resv & ZR).
  destruct (ZdSetDictBrP.sd_env m L HA pv z1 X1 S p gh dict inp lo spf cap outp resv SA ST SPL ATL SAP PVI I0 IL IAP
              SP47 PV47)
    as (M1 & M2 & M3 & M4 & M5 & M6 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & AP & LFI & SI & HD2 & PV2).
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP0 & DI).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & EMA & _) & _ & TIR & TOR & ADR & DTR & _).
  pose proof DZ as DZ0. destruct DZ0 as (_ & HBr & _ & _ & _ & _ & EHSH & _ & EWIN & _).
  pose proof DI as DI0. destruct DI0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW & _).
  assert (HS : 0 <= ds_hash_shift X1) by (rewrite EHSH; apply Z.div_pos; clear - HBr; lia).
  set (zp := zp_of inp outp resv) in *.
  set (Xs := set_strm (set_gzhead X1 gh) (cstrm_of_call (mkZCall dict cap z1))) in *.
  set (Xe := nm Xs (ds_ins_h X1 mod 2 ^ 32) (ds_match_start X1 mod 2 ^ 32)).
  (* the E1 entry *)
  assert (HFW : FillWinMem.fw_pre DPImg.psegs SL SD SB 192 m S spf p zp Xe).
  { destruct ZR as (ZSC & _ & _ & ZWA & ZPA & ZHA & _ & ZZL & ZIN & _).
    constructor.
    - refine (conj _ (conj ZWA (conj ZPA (conj ZHA (conj ZZL ZIN))))).
      apply (ZdSetDictP1.dsl_cong m S p Xs Xe ZSC eq_refl).
      + unfold C32. change (ds_ins_h X1 mod 2 ^ 32 = ds_ins_h X1 mod 2 ^ 32 mod 2 ^ 32). rewrite Z.mod_mod by lia.
        reflexivity.
      + unfold C32. change (ds_match_start X1 mod 2 ^ 32 = ds_match_start X1 mod 2 ^ 32 mod 2 ^ 32).
        rewrite Z.mod_mod by lia. reflexivity.
      + reflexivity.
    - exact (fw_wf_entry X1 S p gh dict cap z1 (ds_ins_h X1 mod 2 ^ 32) (ds_match_start X1 mod 2 ^ 32) DZ DI BY L0 W0 PB HB
               ltac:(apply Z.mod_pos_bound; lia) ltac:(apply Z.mod_pos_bound; lia) TIR DB DL).
    - change (ds_lookahead X1 < MIN_LOOKAHEAD). rewrite L0. reflexivity.
    - exact M1.
    - exact M2.
    - exact M3.
    - exact M4.
    - exact M5.
    - exact M6.
    - exact B1.
    - exact B2.
    - exact B3.
    - exact B4.
    - exact B5.
    - exact B6.
    - exact B7.
    - exact AP. }
  assert (HROM : CalleeKits6p.ROM6p m) by (intros i Hi; apply (U2Kit.pristine_of_mem_inv m MI); clear - Hi; lia).
  assert (HW0 : 0 <= ds_high_water Xe <= 2 * ds_w_size Xe)
    by (change (0 <= ds_high_water X1 <= 2 * ds_w_size X1); clear - HW EWIN; lia).
  set (regs := mkR ra (Z_to_bv 64 spf) gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 ai) (Z_to_bv 64 S) (Z_to_bv 64 inp) a2
                   a3 a4 a5 a6 a7 ni (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 pv) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  assert (O21 : OP.getr regs 21 = SymEx2Expr.zw (p_strm p)) by (rewrite PS; reflexivity).
  assert (O20 : OP.getr regs 20 = SymEx2Expr.zw (S + 5932)) by reflexivity.
  assert (O18 : OP.getr regs 18 = SymEx2Expr.zw (bv_unsigned ni))
    by (unfold SymEx2Expr.zw; rewrite Z_to_bv_bv_unsigned; reflexivity).
  assert (O9 : OP.getr regs 9 = SymEx2Expr.zw (bv_unsigned (Z_to_bv 64 ai)))
    by (unfold SymEx2Expr.zw; rewrite Z_to_bv_bv_unsigned; reflexivity).
  assert (O19 : OP.getr regs 19 = SymEx2Expr.zw (bv_unsigned (Z_to_bv 64 w)))
    by (unfold SymEx2Expr.zw; rewrite Z_to_bv_bv_unsigned; reflexivity).
  destruct (@SetDict6pD.sd_body (OP.mkFP F fc) m S spf p zp Xe CalleeKits6p.ROM6p HFW W0 HD2 PV2 HROM
              CalleeKits6p.rom_local6p_ok CalleeKits6p.memcpy_run6p_ok Memset6_runp.memset_run6p_ok
              CalleeKits6p.adler32_run6p_ok LFI SI regs (bv_unsigned ni) (bv_unsigned (Z_to_bv 64 ai))
              (bv_unsigned (Z_to_bv 64 w)) eq_refl eq_refl eq_refl O21 O20 O18 O9 O19 (wr64 _) (wr64 _) (wr64 _) L0 HW0)
    as (R & m' & RUN & DSC & DWA & DPA & DHA & ZL & _ & HWe & HHe & _ & AG & GR & _ & R13 & KEEP).
  (* the E1 result as the model's *)
  destruct (ye_rel X1 gh cap z1 dict HS) as (a2' & b2' & EYE & Ca & Cb).
  set (YE := setdict_outer (Z.to_nat (cs_avail_in (ds_strm Xe) + 2)) (fill_window Xe)) in *.
  assert (EYE' : YE = nm (avo (gzo Y gh) cap) a2' b2') by exact EYE.
  clearbody YE. subst YE.
  (* the model's facts *)
  assert (KZ : kz Y = kz X1).
  { change (kz (setdict_outer (Z.to_nat (zlength dict + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall dict 0 z1)))))
            = kz X1).
    rewrite kz_outer, kz_fill_window, kz_set_strm. reflexivity. }
  assert (SK : SKEEP (set_strm X1 (cstrm_of_call (mkZCall dict 0 z1))) Y).
  { pose proof (fw_skeep (set_strm X1 (cstrm_of_call (mkZCall dict 0 z1))) W0) as K0.
    pose proof K0 as (_ & _ & _ & _ & _ & _ & K7).
    eapply SKEEP_trans; [exact K0|]. apply sdo_skeep. rewrite K7. exact W0. }
  destruct SK as (SK1 & SK2 & SK3 & SK4 & _).
  (* the run back on the walk *)
  replace ((waddr! (AddrP.f_deflateSetDictionary + 0x158)) : word)
    with (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x158))) in RUN by (apply bv_eq; reflexivity).
  replace ((waddr! (AddrP.f_deflateSetDictionary + 0x4c)) : word)
    with (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x4c))) in RUN by (apply bv_eq; reflexivity).
  eapply (evt_of_msteps_mkR psegs _ regs F _ _ fc m m' (seg_rom psegs) R); [apply rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER.
  subst R. unfold regs in KEEP. apply keep_sdb_mkR in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  change (y13 = SymEx2Expr.zw 0) in R13. subst y13.
  exists y1, y5, y6, y7, y10, y11, y12, y14, y15, y16, y17, y22, y28, y29, y30, y31, m'.
  split; [reflexivity|].
  destruct (ZdSetDictBrP.sd_env2 m L HA pv z1 X1 S p gh lo spf Xe SA SPL ATL SAP PVI SP47 eq_refl eq_refl)
    as (E2a & E2b & E2c & E2d).
  assert (WM : wmono psegs m m') by exact (mem_grows_wmono psegs m m' GR).
  split; [intros x Hx; apply AG; exact (E2b _ Hx)|].
  split; [exact WM|].
  split.
  { apply (mem_inv_agree _ m m' MI AG). intros x Hin.
    destruct (E2a x Hin) as [Hx|Hx]; [left; exact Hx | right; clear - Hx; lia]. }
  split; [exact (ZdBrP.stk_grows m m' lo spf ST GR WM)|].
  rewrite PS in ZL.
  exact (ZdSetDictP1.sd_post_srep m m' L HA pv z1 X1 S p gh _ Y a2' b2' cap w (bv_unsigned (Z_to_bv 64 w)) _ inp outp resv ma
           SA WM AG E2c E2d DSC DWA DPA DHA ZL eq_refl HWe (proj2 HHe) Ca Cb (c32_bv w) WRg KZ
           ltac:(rewrite SK4; exact EMA) ltac:(rewrite SK2; exact TOR) ltac:(rewrite SK1; exact ADR)
           ltac:(rewrite SK3; exact DTR)).
Qed.

End Env.
