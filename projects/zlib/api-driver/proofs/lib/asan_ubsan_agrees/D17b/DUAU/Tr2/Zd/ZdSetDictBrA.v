(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                  , the BOTH (ASan + UBSan) image: the both twin of                       (today's template),
   its Require sentences and module paths moved to the Both tree. NUMBERS: setdict's frame 304 -> 288 (both
   deflateSetDictionary f_deflateSetDictionary+0x0, l.96550 `add sp,sp,-288`) and fill_window's stack budget 4416 -> 4464 (the laid
   Both/D6A/FillWin6aA.FW_STK_val; the laid Both/DUA/Zd/ZdStmtA.SD_STACK_A = 288 + 4464). WORDS: none in a head.
   The proof of sd_envA gains ONE step at its end: the both A_sdbStmt.asd_env's last conjunct, UBSan's
   TrApi6a.UBT S p, from the representation's facts. *)
(*              (ASan deflate, deflateSetDictionary's whole call): the bridge into the body piece A_sdbStmt.asdA_body
   at fill_window's entry, the ASan twin of        's                    (and of ZdSetDictU2.fw_wf_entry): the E1 view
   asd_env from ZdRepA's representation at the twin with wrap 0 and lookahead 0 (srep_defA_at_hz), the stack, the
   footprint and the runtime's shadow facts (ZdStmtA's zd_fpA / slice_okA form). The ROM predicate the E1 callees
   carry is the memory invariant ([ROMA]). *)
(*               no 11-15 address literal is left in comments: the listing addresses (both-patched.dis e786d02d, which sits
   0xde8 above the       Both table in deflate.c's code) are written function + offset (                      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout ZSLayout.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

(** the ROM predicate of the E1 callees: the memory invariant (no byte stored into a read-only segment) *)
Definition ROMA (m : mem) : Prop := Mem.mem_inv Segs6a.s6a_segs m.

Lemma rom_localA : DKBase6a.rom_local6a ROMA.
Proof.
  split; [| intros m H; exact H].
  intros m m' MI E a b H. unfold ROMA, Mem.mem_inv in *.
  destruct (Z_lt_le_dec (bv_unsigned a) DKBase6a.IMG6A_LO) as [Lo|Lo];
    [| destruct (Z_lt_le_dec (bv_unsigned a) DKBase6a.IMG6A_HI) as [Hi|Hi]].
  - unfold Mem.ro_addr. change Segs6a.s6a_segs with psegs.
    rewrite ref_find_segment_none by (unfold DKBase6a.IMG6A_LO in Lo; lia). reflexivity.
  - rewrite (E a ltac:(lia)) in H. exact (MI a b H).
  - unfold Mem.ro_addr. change Segs6a.s6a_segs with psegs.
    rewrite ref_find_segment_none by (unfold DKBase6a.IMG6A_HI in Hi; lia). reflexivity.
Qed.

(** the E1 entry state's fill_window invariant, from the twin's sizes / invariant / bytes (U's ZdSetDictU2.fw_wf_entry
    over ZdRepA's dsizesA / dsk_invA / dsk_bytesA) *)
Lemma fw_wf_entryA : forall X1 S p gh (dict : list Z) cap z1 a b,
  ZdRepA.dsizesA X1 -> ZdRepA.dsk_invA X1 S p -> ZdRepA.dsk_bytesA X1 ->
  ds_lookahead X1 = 0 -> ds_wrap X1 = 0 ->
  (forall i, 0 <= i < ds_w_size X1 -> 0 <= arr_get (ds_prev X1) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X1 -> 0 <= arr_get (ds_head X1) i < 65536) ->
  0 <= ds_high_water X1 <= ds_window_size X1 -> 0 <= ds_insert X1 <= ds_strstart X1 ->
  0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> 0 <= zs_total_in z1 < 2 ^ 64 ->
  Forall (fun x => 0 <= x < 256) dict -> zlength dict < 2 ^ 32 ->
  fw_wf (ds_w_size X1) (ds_hash_size X1)
    (SetDict6uN.nm (set_strm (set_gzhead X1 gh) (cstrm_of_call (mkZCall dict cap z1))) a b).
Proof.
  intros X1 S p gh dict cap z1 a b DZ DI BY L0 W0 PB HB HW INS Ha Hb TI DB DL.
  destruct DZ as (WB & HBr & EWS & EWM & EHS & EHM & EHSH & _ & EWIN & LW & LP & LH & _ & _).
  destruct DI as (_ & _ & _ & _ & _ & _ & SS0 & _ & SSW & _).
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
    change (0 <= arr_get (arr_of_list dict) i < 256). rewrite (ZdDeflRepA.arr_get_of_listA dict i Hi).
    rewrite Forall_forall in DB. apply DB. apply nth_In. unfold zlength in Hi. lia.
Qed.

(** ** the regions' shadow and footprint facts *)

(** a slice of a slice *)
Lemma slice_subA : forall RNG (m : mem) A k A' k', ZdStmtA.slice_okA RNG m A k -> A <= A' -> A' + k' <= A + k ->
  ZdStmtA.slice_okA RNG m A' k'.
Proof. intros RNG m A k A' k' H H1 H2 P n HP Hn Hn0. apply H; lia. Qed.

Lemma slice_atA : forall RNG (m : mem) P n, ZdStmtA.slice_okA RNG m P n -> 0 < n ->
  shz psegs m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.
Proof. intros RNG m P n H Hn. apply H; lia. Qed.

(** a grant lies in its block: the block's slice facts, its side of the free stack, its addresses in fp_blksA *)
Lemma grant_sliceA : forall RNG (m : mem) hdr L ids b ptr n, 0 <= hdr -> ZRepA.grant_atA hdr L b ptr n -> In b ids ->
  (forall b blk, In b ids -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  ZdStmtA.slice_okA RNG m ptr n.
Proof.
  intros RNG m hdr L ids b ptr n Hh (blk & Eb & Ep & En) Hb H.
  apply (slice_subA RNG m (snd (fst blk)) (snd blk)); [exact (H b blk Hb Eb) | lia | lia].
Qed.

Lemma grant_stkA : forall hdr L pv ds lo sp b ptr n, 0 <= hdr ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv ds) ->
  In b (LibRepA.def_blksA ds) -> ZRepA.grant_atA hdr L b ptr n -> ptr >= sp \/ ptr + n <= lo.
Proof.
  intros hdr L pv ds lo sp b ptr n Hh SAP Hb G.
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ b ptr n Hh Hb G) as (lo' & hi' & HI & L1 & L2 & _).
  unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [_ SAP].
  rewrite Forall_forall in SAP. specialize (SAP _ HI). cbn [fst snd] in SAP. lia.
Qed.

Lemma grant_fpA : forall hdr L ids b ptr n a, 0 <= hdr -> In b ids -> ZRepA.grant_atA hdr L b ptr n ->
  ptr <= a < ptr + n -> LibRepA.fp_blksA L ids a.
Proof.
  intros hdr L ids b ptr n a Hh Hb (blk & Eb & Ep & En) Ha. exists b, blk. split; [exact Hb|]. split; [exact Eb|].
  unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia.
Qed.

(** a writable shadow window restricts to any sub-window (ShadowKitA.shw_sub without its 0 <= P) *)
Lemma shw_subA : forall (m : mem) P len P' len',
  P <= P' -> 0 < len' -> P' + len' <= P + len ->
  ShadowWrA.shw Segs6a.s6a_segs m P len -> ShadowWrA.shw Segs6a.s6a_segs m P' len'.
Proof.
  intros m P len P' len' HPP HL' HE H.
  unfold ShadowWrA.shw, Mem.wr_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct H as (H0 & H1 & H).
  rewrite Z2Nat.id in H1, H by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. specialize (H (P' / 8 - P / 8 + i) ltac:(Z.div_mod_to_equations; lia)).
  replace (P' / 8 + SHB + i) with (P / 8 + SHB + (P' / 8 - P / 8 + i)) by lia. exact H.
Qed.

(** fill_window's runtime window (rwin: inside [0, 2^47), nonempty) from asan_win over a nonempty slice covering it *)
Lemma rwin_of_winA : forall (m : mem) P k n, Callee6a.asan_win m P k -> 0 < k -> 0 <= n <= k ->
  DeflKitA6a.rwin m P n.
Proof.
  intros m P k n (HA & HK & RLO & RHI & H1 & H2 & H3 & H4 & H5) Hk Hn.
  assert (P0 : 0 <= P /\ P + k + 8 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in HA; lia).
  split; [unfold amem_rng in *; lia|].
  apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia].
  destruct H1 as (qL & EL). destruct H2 as (qH & EH).
  assert (A1 : qL <= P / 64) by (apply Z.div_le_lower_bound; lia).
  assert (A2 : (P + k + 63) / 64 < qH + 1) by (apply Z.div_lt_upper_bound; lia).
  exists (64 * (P / 64)), (64 * ((P + k + 63) / 64)).
  split; [rewrite Z.mul_comm; apply Z_mod_mult|]. split; [rewrite Z.mul_comm; apply Z_mod_mult|].
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|].
  apply (shw_subA m RLO (RHI - RLO)); [Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia
                                      | Z.div_mod_to_equations; lia | exact H5].
Qed.

(** the shadow windows' footprint of a sub-slice (A_uwbodyF.win_shad_rng_sub) *)
Lemma wsr_subA : forall RNG P n P' n', CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  CalleeF6a.win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H P0 L1 L2 L3. unfold CalleeF6a.win_shad_rng in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8.
  - assert (64 * (P / 64) <= 64 * (P' / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
    assert (64 * (P / 64) / 8 <= 64 * (P' / 64) / 8) by (apply Z.div_le_mono; lia). lia.
  - assert (64 * ((P' + n' + 63) / 64) <= 64 * ((P + n + 63) / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
    assert (64 * ((P' + n' + 63) / 64) / 8 <= 64 * ((P + n + 63) / 64) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

(** ** the E1 environment at fill_window's entry *)

(** the E1 state: the twin with the dictionary's tail [inb] as the stream (the driver's avail_out [cap]), the gzhead
    pointer [gh], ins_h and match_start mod 2^32 *)
Definition sd_XeA (X : deflate_state) (gh : Z) (inb : list Z) (cap : Z) (z : zstrm) : deflate_state :=
  SetDict6uN.nm (set_strm (set_gzhead X gh) (cstrm_of_call (mkZCall inb cap z))) (ds_ins_h X mod 2 ^ 32)
    (ds_match_start X mod 2 ^ 32).

(**     speed (            , proof only): the placed ASan r2 twin's zst_nmA (         ,     ), AddrA -> AddrAU: the first
    field of fill_window's precondition across [SetDict6uN.nm], over a VARIABLE state [W] (sd_envA's Qed re-did these
    conversions through the setter chain of [sd_XeA]: 26.2 s). A new local lemma; every 11-15 statement unchanged *)
Lemma zst_nmA : forall (m : mem) S p zp (W : deflate_state) a b,
  FillWinMem.zst Segs6a.s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m S p zp W ->
  a = ds_ins_h W mod 2 ^ 32 -> b = ds_match_start W mod 2 ^ 32 ->
  FillWinMem.zst Segs6a.s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m S p zp
    (SetDict6uN.nm W a b).
Proof.
  intros m S p zp W a b (ZSC & ZWA & ZPA & ZHA & ZZL & ZIN) -> ->.
  refine (conj _ (conj ZWA (conj ZPA (conj ZHA (conj ZZL ZIN))))).
  apply (ZdSetDictA1.dsl_congA m S p _ _ ZSC).
  - reflexivity.
  - unfold SetDict6uN.C32. change (ds_ins_h W mod 2 ^ 32 = ds_ins_h W mod 2 ^ 32 mod 2 ^ 32).
    rewrite Z.mod_mod by (clear; lia). reflexivity.
  - unfold SetDict6uN.C32. change (ds_match_start W mod 2 ^ 32 = ds_match_start W mod 2 ^ 32 mod 2 ^ 32).
    rewrite Z.mod_mod by (clear; lia). reflexivity.
  - reflexivity.
Qed.

(** asdA_body's E1 view [asd_env] (sp: the entry sp, the frame at sp - 288: the BOTH image, a 288-byte frame; ASan
    1.4: 304)
    from the representation at the twin [X]
    (wrap 0, lookahead 0), the stream's cursors naming the dictionary's tail [inb] at [inp], the free stack below the
    frame with its zero shadow, and the footprint / shadow facts of the stream, its blocks and the tail *)
Lemma sd_envA : forall (RNG : footprint) za zf hdr (m : mem) L HA pv z X S p gh (inb : list Z) inp lo sp cap outp,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr ->
  ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp cap -> bytes_at psegs m inp (Stdio.to_bytes inb) ->
  mem_inv psegs m -> rt_cellsA m -> Ck6aStmt.ck_tabs_shz0 m ->
  stk psegs m lo (sp - 288) -> lo + 4464 <= sp - 288 -> AddrAU.img_hi <= lo -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 ->
  stk_shz0 psegs m (sp - 288) 4464 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG Ck6aStmtF.IMGSH6A_RLO Ck6aStmtF.IMGSH6A_RLEN ->
  rng RNG (sp - 288 - 4464) 4464 -> ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  0 < inp -> (inp + zlength inb <= lo \/ sp <= inp) ->
  (forall a, inp - 1 <= a < inp + zlength inb -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  ZdStmtA.slice_okA RNG m inp (Z.max 1 (zlength inb)) ->
  Forall (fun x => 0 <= x < 256) inb -> zlength inb < 2 ^ 32 ->
  ds_wrap X = 0 -> ds_lookahead X = 0 ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI X -> ds_strstart X - ds_block_start X + zlength inb <= 2 ^ 62 ->
  exists resv ma, ZdRepA.zmsg_defA (zs_msg z) ma
    /\ asd_env RNG m sp S p (ZdDeflRepA.zp_ofA inp outp resv za zf ma) (sd_XeA X gh inb cap z) ROMA.
Proof.
  intros RNG za zf hdr m L HA pv z X S p gh inb inp lo sp cap outp SA H0 CUR BI MI RTC CKT ST SPL LIH LHM SP47 SSH SAP
         RI RS RF RV RB I0 IL IAP RD DB DL W0 L0 PB HB BS RM.
  destruct (ZdDeflRepA.zst_of_srepA za zf hdr m L HA pv z X S p gh inb inp outp cap SA CUR BI) as (resv & ma & EMA & ZT).
  exists resv, ma. split; [exact EMA|].
  pose proof (zlength_nonneg inb) as LEN0.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0.
  destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TIR & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DZ as DZ0. destruct DZ0 as (WB & HBr & EWS & EWM & EHS & EHM & EHSH & ELB & EWIN & LW & LP & LH & LB & EPBS).
  pose proof DI as DI0.
  destruct DI0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM & P16 & PIH & P47 & PAM
                   & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & HW & INS).
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & _ & _).
  destruct WR as (WRS & WRW & WRP & WRH & _ & WRZ).
  destruct SH as (SHZ & SHS & SHWn & SHP & SHH & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & _).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH).
  assert (WS9 : 512 <= ds_w_size X) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size X) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  unfold ZdRepA.dsk_apartA in AP.
  rewrite LW in GW, WRW, W47, WAM, SHWn, AP. rewrite LP in GP, WRP, P47, PAM, SHP, AP.
  rewrite LH in GH, WRH, H47, HAM, SHH, AP.
  rewrite PS in WRZ, STI, STA, SHZ.
  change ZdRepA.DS_SIZE_A with 5968 in GS, WRS, S47, SAM, SHS, AP.
  (* the regions: their slices and their side of the free stack *)
  pose proof (grant_sliceA RNG m hdr L _ _ S 5968 H0 GS IS RB) as SLS.
  pose proof (grant_sliceA RNG m hdr L _ _ _ _ H0 GW IW RB) as SLW.
  pose proof (grant_sliceA RNG m hdr L _ _ _ _ H0 GP IP RB) as SLP.
  pose proof (grant_sliceA RNG m hdr L _ _ _ _ H0 GH IH RB) as SLH.
  pose proof (grant_stkA hdr L pv X lo sp _ S 5968 H0 SAP IS GS) as KS.
  pose proof (grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IW GW) as KW.
  pose proof (grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IP GP) as KP.
  pose proof (grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IH GH) as KH.
  assert (KV : pv >= sp \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  (* the dictionary's tail against the regions *)
  assert (AXI : forall b Y n, In b (LibRepA.def_blksA X) -> ZRepA.grant_atA hdr L b Y n -> 0 < n ->
             FillWinMem.apart (Y, n) (inp, zlength inb)).
  { intros b Y n Hb G Hn. apply ZdDeflRepA.apart_belowA; [exact Hn | exact LEN0 |]. intros x Hx Hy.
    apply (proj2 (IAP x Hy)). exact (grant_fpA hdr L _ b Y n x H0 Hb G Hx). }
  pose proof (AXI _ _ _ IS GS ltac:(clear; lia)) as ASI.
  pose proof (AXI _ _ _ IW GW ltac:(clear - WS9; lia)) as AWI.
  pose proof (AXI _ _ _ IP GP ltac:(clear - WS9; lia)) as API.
  pose proof (AXI _ _ _ IH GH ltac:(clear - HS8; lia)) as AHI.
  assert (AVI : FillWinMem.apart (pv, 112) (inp, zlength inb)).
  { apply ZdDeflRepA.apart_belowA; [clear; lia | exact LEN0 |]. intros x Hx Hy. apply (proj1 (IAP x Hy)).
    unfold LibRepA.fp_strmA. exact Hx. }
  clear AXI.
  unfold FillWinMem.apart in ASI, AWI, API, AHI, AVI. cbn [fst snd] in ASI, AWI, API, AHI, AVI.
  (* the slices' facts *)
  destruct (slice_atA RNG m inp _ RD ltac:(clear; lia)) as (_ & DWIN & DRNG & DWSR).
  pose proof DWIN as (DAM & _).
  assert (IBD : 0 <= inp /\ inp + Z.max 1 (zlength inb) + 8 <= 2 ^ 47)
    by (clear - DAM; unfold amem_rng, SHB, HIGHMEM_LO in DAM; lia).
  destruct (slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (slice_atA RNG m _ _ SLW ltac:(clear - WS9; lia)) as (_ & WinW & RgW & WsW).
  destruct (slice_atA RNG m _ _ SLP ltac:(clear - WS9; lia)) as (_ & _ & RgP & WsP).
  destruct (slice_atA RNG m _ _ SLH ltac:(clear - HS8; lia)) as (_ & _ & RgH & WsH).
  destruct (slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  clear SLS SLW SLP SLH RV RB.
  (* the maps *)
  assert (MF : MemRel.mapped m (sp - 288 - 4464) 4464)
    by (apply (ZdDeflRepA.mapped_of_stkA m lo (sp - 288)); [exact ST | clear - SPL; lia | clear; lia | exact LIH]).
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (MW : MemRel.mapped m (p_window p) (2 * ds_w_size X))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRW | right; exact WIH]).
  assert (MP : MemRel.mapped m (p_prev p) (2 * ds_w_size X))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRP | right; exact PIH]).
  assert (MH : MemRel.mapped m (p_head p) (2 * ds_hash_size X))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRH | right; exact HIH]).
  assert (MV : MemRel.mapped m pv 112) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRZ | right; exact STI]).
  (* the pairwise apartness of the state's ranges *)
  cbn [ZdRepA.all_apartA] in AP. destruct AP as (AV & AS & AW & AP' & AH & _).
  repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end.
  cbn [fst snd] in *.
  unfold asd_env, sd_XeA.
  split.
  { (* fill_window's precondition *)
    constructor.
    - (*     speed (            , proof only): the twin's zst_nmA (         's     ) over a VARIABLE state *)
      exact (zst_nmA m S p _ _ _ _ ZT eq_refl eq_refl).
    - exact (fw_wf_entryA X S p gh inb cap z (ds_ins_h X mod 2 ^ 32) (ds_match_start X mod 2 ^ 32) DZ DI BY L0 W0 PB HB
               HW INS ltac:(apply Z.mod_pos_bound; clear; lia) ltac:(apply Z.mod_pos_bound; clear; lia) TIR DB DL).
    - change (ds_lookahead X < MIN_LOOKAHEAD). rewrite L0. reflexivity.
    - exact MF.
    - exact MS.
    - exact MW.
    - exact MP.
    - exact MH.
    - rewrite PS. exact MV.
    - (* both: FW_STK is a sum of named frames; its value comes by the laid FW_STK_val *)
      rewrite FillWin6aA.FW_STK_val. clear - SPL LIH SP47. lia.
    - unfold dsl_SIZE. clear - S0 S47. lia.
    - change (0 < p_window p /\ p_window p + 2 * ds_w_size X <= 2 ^ 63). clear - WIH W47. lia.
    - change (0 <= p_prev p /\ p_prev p + 2 * ds_w_size X <= 2 ^ 63). clear - PIH P47. lia.
    - change (0 <= p_head p /\ p_head p + 2 * ds_hash_size X <= 2 ^ 63). clear - HIH H47. lia.
    - rewrite PS. unfold zsl_SIZE. clear - STA. unfold amem_rng, SHB, HIGHMEM_LO in STA. lia.
    - change (0 <= inp /\ inp + arr_len (arr_of_list inb) < 2 ^ 63). rewrite arr_len_of_list. clear - I0 IBD. lia.
    - change (FillWinMem.apart_all [(sp - 288 - 4464, 4464); (S, 5968); (p_window p, 2 * ds_w_size X);
                                    (p_prev p, 2 * ds_w_size X); (p_head p, 2 * ds_hash_size X); (p_strm p, 112);
                                    (inp, arr_len (arr_of_list inb))]).
      rewrite arr_len_of_list, PS.
      cbn [FillWinMem.apart_all FillWinMem.apart_from]. unfold FillWinMem.apart. cbn [fst snd].
      repeat split;
        first [ assumption | apply or_comm; assumption
              | clear - KS SPL; lia | clear - KW SPL; lia | clear - KP SPL; lia | clear - KH SPL; lia
              | clear - KV SPL; lia | clear - IL SPL; lia ]. }
  split.
  { (* the footprint *)
    (*     speed (            , proof only): the twin's B6 (C) step: the two size projections of the setter chain as
       local equations, rewritten before the refine, so that the kernel meets [2 * ds_w_size X], not the chain under it *)
    assert (PW : ds_w_size (SetDict6uN.nm (set_strm (set_gzhead X gh) (cstrm_of_call (mkZCall inb cap z)))
                              (ds_ins_h X mod 2 ^ 32) (ds_match_start X mod 2 ^ 32)) = ds_w_size X) by reflexivity.
    assert (PH : ds_hash_size (SetDict6uN.nm (set_strm (set_gzhead X gh) (cstrm_of_call (mkZCall inb cap z)))
                                 (ds_ins_h X mod 2 ^ 32) (ds_match_start X mod 2 ^ 32)) = ds_hash_size X) by reflexivity.
    unfold FillWinF6aK.FWF. rewrite PW, PH.
    refine (conj RI (conj RS (conj RF (conj RgS (conj RgW (conj RgP (conj RgH (conj _ (conj _ (conj WsS (conj WsW
              (conj WsP (conj WsH (conj _ _)))))))))))))).
    - rewrite PS. exact RgV.
    - intros _. change (rng RNG inp (arr_len (arr_of_list inb))). rewrite arr_len_of_list.
      apply (rng_sub RNG inp (Z.max 1 (zlength inb))); [exact DRNG | clear; lia | clear; lia].
    - rewrite PS. exact WsV.
    - intros _. change (CalleeF6a.win_shad_rng RNG inp (arr_len (arr_of_list inb))). rewrite arr_len_of_list.
      apply (wsr_subA RNG inp (Z.max 1 (zlength inb)));
        [exact DWSR | clear - I0; lia | clear; lia | clear - LEN0; lia | clear; lia]. }
  split; [exact W0|].
  split; [clear - H16 HIH; lia|].
  split; [clear - P16 PIH; lia|].
  split; [exact MI|].
  split; [exact rom_localA|].
  split.
  { constructor; cbn [ZdDeflRepA.zp_ofA zp_in]; rewrite ?PS; try assumption; try (clear - I0; lia).
    - clear - H16. apply Z.mod_divide in H16; [|lia]. destruct H16 as [k Hk]. rewrite Hk.
      replace (k * 16) with ((k * 8) * 2) by lia. apply Z_mod_mult.
    - clear - P16. apply Z.mod_divide in P16; [|lia]. destruct P16 as [k Hk]. rewrite Hk.
      replace (k * 16) with ((k * 8) * 2) by lia. apply Z_mod_mult. }
  split.
  { (* the shadow *)
    refine (conj RTC (conj CKT (conj SHS (conj SHWn (conj SHP (conj SHH (conj _ (conj _ (conj SSH (conj _ _)))))))))).
    - rewrite PS. exact SHZ.
    - intros P' len' Q1 Q2 Q3. change (inp <= P') in Q1. change (P' + len' <= inp + arr_len (arr_of_list inb)) in Q2.
      rewrite arr_len_of_list in Q2. exact (proj1 (RD P' len' ltac:(clear - Q1; lia) ltac:(clear - Q2; lia) Q3)).
    - exact (rwin_of_winA m (p_window p) (2 * ds_w_size X) (2 * ds_w_size X) WinW ltac:(clear - WS9; lia)
               ltac:(clear - WS9; lia)).
    - intros _. change (DeflKitA6a.rwin m inp (arr_len (arr_of_list inb))). rewrite arr_len_of_list.
      exact (rwin_of_winA m inp (Z.max 1 (zlength inb)) (zlength inb) DWIN ltac:(clear; lia) ltac:(clear - LEN0; lia)). }
  split.
  { (* the bands *)
    refine (conj SAM (conj WAM (conj PAM (conj HAM (conj _ (conj _ (conj _ _))))))).
    - rewrite PS. exact STA.
    - change (amem_rng inp (arr_len (arr_of_list inb))). rewrite arr_len_of_list.
      clear - DAM LEN0. unfold amem_rng in *. lia.
    - rewrite FillWin6aA.FW_STK_val. clear - LHM SPL. lia.
    - clear - SP47. lia. }
  split; [left; exact I0|].
  split.
  { intros x Hx Hi. unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI in Hi.
    unfold FillWin6aA.LF in Hx. rewrite FillWin6aA.FW_STK_val in Hx. cbn [MemRel.in_franges] in Hx. rewrite PS in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]];
      [ clear - Hx Hi LIH SPL | clear - Hx Hi SIH | clear - Hx Hi SIH | clear - Hx Hi SIH | clear - Hx Hi SIH
      | clear - Hx Hi SIH | clear - Hx Hi WIH | clear - Hx Hi PIH | clear - Hx Hi HIH | clear - Hx Hi STI
      | clear - Hx Hi STI ]; lia. }
  split.
  { change (MemRel.disj_franges [(S, dsl_SIZE); (p_window p, 2 * ds_w_size X); (p_prev p, 2 * ds_w_size X);
                                 (p_head p, 2 * ds_hash_size X); (p_strm p, zsl_SIZE); (inp, arr_len (arr_of_list inb))]
              (sp - 288) 288).
    rewrite arr_len_of_list, PS. unfold dsl_SIZE, zsl_SIZE.
    apply MemRel.disj_franges_cons; [clear - KS SPL; lia|].
    apply MemRel.disj_franges_cons; [clear - KW SPL; lia|].
    apply MemRel.disj_franges_cons; [clear - KP SPL; lia|].
    apply MemRel.disj_franges_cons; [clear - KH SPL; lia|].
    apply MemRel.disj_franges_cons; [clear - KV SPL; lia|].
    apply MemRel.disj_franges_cons; [clear - IL SPL; lia|].
    apply MemRel.disj_franges_nil. }
  split; [exact L0|].
  split; [exact BS|].
  split; [exact RM|].
  split; [change (0 <= ds_high_water X <= 2 * ds_w_size X); clear - HW EWIN; lia|].
  (* both: UBSan's premise of fill_window (the state and the stream 8-aligned and not NULL, pending_buf and the
     window not NULL), from the representation's facts (the pending_buf facts B16 .. BAM are named above for it) *)
  (*     speed (            , proof only): each UBT field first by lia over the representation facts that carry it
     (S8 / S16 / S0 / SIH, BIH, WIH, PV0 / PV8 / STI / STA after PS); the 11-15 whole-context lia (36.6 s sentence,
     25.3 s Qed) stays the fallback *)
  constructor; rewrite ?PS;
    first [ assumption | (clear - S0 S8 S16 SIH BIH WIH PV0 PV8 STI STA; lia) | lia ].
Qed.
