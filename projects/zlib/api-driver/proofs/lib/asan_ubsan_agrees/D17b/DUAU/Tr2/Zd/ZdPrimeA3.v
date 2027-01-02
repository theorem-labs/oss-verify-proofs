(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdPrimeA3.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdPrimeA3.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   every function this text walks is EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build (same size
   and instruction count; the differing instructions are PC-relative pairs forming the same objects). port_r4: no WARN / NAME /
   GONE line; retarget_r5: no image literal (output = port). Hand edits after the port (by hand;                     , counts asserted;     decimal 11-15 literals retarget_r5 leaves): 1 x rng RNG 65536         -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/ZdPrimeA3.v (b5 (                ), seat of             ,           ), handed in in
                            NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value by the converter: deflatePrime+0x2b4: SET BY HAND to the both loop head + 0x300
   (read on the both listing l.98995: `969e0: lb a0,0(s5)`, the first instruction of the trip; the pc of
   Both/DUA/Zd/ZdPrimeA1W.apr_iterA).
   BOTH image (b5,           ): THE STATEMENT apr_tripA IS RE-STATED, in registers only:
   - the trip's start: bits is in s11 (x27; ASan s1 = x9, which is an unknown word x9 here); s7 .. s10 (x23 .. x26)
     hold 30, -1, 31 and the granule's shadow address (ASan: s7 = -1, s8 the shadow address, s9 / s10 unknown);
   - back from _tr_flush_bits: `put` is in s1 (x9; ASan s11 = x27) and bits stays in x27; the both contract's
     clobber set makes x7, x28, x29, x30 unknown words too (y7, y28, y29, y30; ZdPrimeA2's re-stated continuation).
   No premise is added or dropped. The trip is cited in the W text (the split by name).
   The comments below are the ASan template's. *)
(* reloc14 44daf257af5180f53d1faf3fe81df6f1 *)
(*              (ASan deflate, deflatePrime's whole call, part 3,           ): one trip of deflatePrime's loop on the
   representation (U's ZdPrimeU.dp_trip): from the loop's head, ZdPrimeA1.apr_iterA's two stores, _tr_flush_bits through
   ZdPrimeA2.tr_flush_bits_siteA (the contract a premise), and srep_defA_at_hz at ZdPrimeKit2A.dp_step after the call:
   [dp_step_invA] (U's dp_step_inv for ZdRepA's model facts), [srep_upd_fbA] (ZdResetA3.srep_upd_trA with the pending
   buffer's bytes rewritten, its length kept), the C2 cell bridges, [apr_tripA]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrSmallApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
(*         A_updwinF's general lemmas are cited from ZdLiftKit3A *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdResetA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA1W.   (* b5: the trip's walk is in the W text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
(*                    the trip's model-level items come from DUA/Zd/ZdPrimeKit2A (word for word U's ZdPrimeU's), so
   this text does not wait for U's deflatePrime walk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdPrimeKit2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit3A.   (*         general lemmas, copies of A_updwinF's *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation SL := AddrAU.d_static_l_desc.
#[local] Abbreviation SD := AddrAU.d_static_d_desc.
#[local] Abbreviation SB := AddrAU.d_static_bl_desc.

(** ** u16 cells: the kit's C2 and E1's cell *)

Lemma rw2_cellA : forall (m : mem) a v, rw_cells psegs m a [C2 (Z_to_bv 64 v)] -> MemRel.cell Segs6a.s6a_segs m a 2 v.
Proof.
  intros m a v ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (bytes_at_rdn psegs m a _ 0 2 B ltac:(rewrite length_le2; lia)) as R.
  rewrite Z.add_0_r in R. unfold wa in R. unfold MemRel.cell, SymEx2Expr.zw. unfold Segs6a.s6a_segs.
  rewrite BridgeKit.rdn_conv. rewrite R. cbn [skipn]. rewrite firstn_all2 by (rewrite length_le2; lia).
  rewrite CellBridge.le2_Z_to_bv. reflexivity.
Qed.

Lemma rw_of_cell2A : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 2 v -> MemRel.mapped m a 2 -> 0 <= a ->
  a + 2 <= 2 ^ 64 -> rw_cells psegs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CellBridge.cell_ro_cells_C2 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply A_ckitF.wr_at_of_mapped; [exact M | lia | lia].
Qed.

(** ** one trip keeps ZdRepA's model facts (U's ZdPrimeU.dp_step_inv) *)

Lemma dp_step_invA : forall X S p bits value,
  ZdRepA.dsk_rangesA X -> ZdRepA.dsizesA X -> ZdRepA.dsk_bytesA X -> ZdRepA.dsk_invA X S p ->
  0 <= bits <= 16 ->
  (*                  , zlib 1.4: the trip's exact room (1.4's check is pending_buf_size - pending <
     (bi_valid + bits) >> 3, so two spare bytes are not always there; 1.3.1's premise was pending_out + pending + 2) *)
  ds_pending_out X + ds_pending (ZdPrimeKit2A.dp_step X bits value) <= ds_pending_buf_size X ->
  let X' := ZdPrimeKit2A.dp_step X bits value in
  ZdRepA.dsk_rangesA X' /\ ZdRepA.dsizesA X' /\ ZdRepA.dsk_bytesA X' /\ ZdRepA.dsk_invA X' S p
  /\ ds_gzhead X' = ds_gzhead X /\ ds_window X' = ds_window X /\ ds_prev X' = ds_prev X /\ ds_head X' = ds_head X
  /\ arr_len (ds_pending_buf X') = arr_len (ds_pending_buf X)
  /\ ds_self_blk X' = ds_self_blk X /\ ds_window_blk X' = ds_window_blk X /\ ds_prev_blk X' = ds_prev_blk X
  /\ ds_head_blk X' = ds_head_blk X /\ ds_pending_buf_blk X' = ds_pending_buf_blk X
  /\ ds_pending X' <= ds_pending X + 2 /\ ds_pending_out X' = ds_pending_out X
  /\ ds_pending_buf_size X' = ds_pending_buf_size X /\ ds_lit_bufsize X' = ds_lit_bufsize X /\ ds_status X' = ds_status X
  /\ (ds_bi_valid X + ZdPrimeKit2A.dp_put X bits = 16 -> ds_bi_valid X' = 0).
Proof.
  intros X S p bits value RG DZ DB DI BR ROOM. cbv zeta. unfold ZdPrimeKit2A.dp_step in *.
  pose proof DI as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM
                    & P16 & PIH & P47 & PAM & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & HWR & INS).
  destruct (ZdPrimeKit2A.dp_put_range X bits ltac:(lia) ltac:(lia)) as (PR1 & PR2). unfold Buf_size in PR1.
  assert (BVM : 0 <= ds_bi_valid (ZdPrimeKit2A.dp_mid X bits value) <= 16)
    by (cbn [ds_bi_valid ZdPrimeKit2A.dp_mid set_bi_valid]; lia).
  assert (BBM : 0 <= ds_bi_buf (ZdPrimeKit2A.dp_mid X bits value) < 2^16).
  { cbn [ds_bi_buf ZdPrimeKit2A.dp_mid set_bi_valid set_bi_buf]. apply ZdPrimeKit2A.lor16; [lia|].
    unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  destruct (ZdPrimeKit2A.flush_inv (ZdPrimeKit2A.dp_mid X bits value) BVM BBM)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20
        & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32).
  cbn [ZdPrimeKit2A.dp_mid set_bi_valid set_bi_buf ds_status ds_wrap ds_level ds_pending_out ds_strstart ds_lookahead
       ds_window_size ds_high_water ds_pending_buf_size ds_w_bits ds_hash_bits ds_w_size ds_w_mask ds_hash_size
       ds_hash_mask ds_hash_shift ds_lit_bufsize ds_window ds_prev ds_head ds_pending_buf ds_gzhead ds_self_blk
       ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_pending ds_bi_valid ds_bi_buf]
    in F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19, F20, F21, F22, F23, F24,
       F25, F26, F27, F28, F29, F30, F32.
  assert (FIN : ds_insert (tr_flush_bits (ZdPrimeKit2A.dp_mid X bits value)) = ds_insert X)
    by (rewrite ZdPrimeKit2A.flush_insert; reflexivity).
  set (X' := tr_flush_bits (ZdPrimeKit2A.dp_mid X bits value)) in *.
  clear DI.
  unfold ZdRepA.dsk_rangesA, ZdRepA.dsizesA, ZdRepA.dsk_bytesA, ZdRepA.dsk_invA in *.
  rewrite F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19, F20, F21, F22, F23, F24,
    F25, F26, F27, FIN.
  destruct DB as (DBW & DBP).
  (*              (proof only,     ; 15.5 s u before): the field equations already rewritten into the goal leave the
     context (F21 / F32 stay: the last conjunct reads them), and lia is not tried on the forall conjunct *)
  clear F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 F17 F18 F19 F20 F22 F23 F24 F25 F26 F27 FIN.
  repeat match goal with |- _ /\ _ => split end.
  all: first [assumption | reflexivity | idtac].
  (* 47 goals left (      z38: 13.6 s u as one sentence, about 0.29 s each): lia four goals per sentence, the last goals
     first so the numbers do not move; the forall conjunct stays for the line below *)
  44-47: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  40-43: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  36-39: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  32-35: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  28-31: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  24-27: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  20-23: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  16-19: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  12-15: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  8-11: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  4-7: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  1-3: first [(match goal with |- forall _ : Z, _ => fail 1 | |- _ => lia end) | idtac].
  intros i Hi. apply F32; [exact DBP | rewrite F21; exact Hi].
Qed.

(** ** srep_defA_at_hz across a write set that covers the struct and the pending buffer (ZdResetA3.srep_upd_trA with
    the buffer's bytes given at the new memory and only its length kept) *)

Lemma srep_upd_fbA : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' gh) ->
  DS6a.ds6a_arrays m' S ds' -> DS6a.ds6a_pendA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  TreeModel.tree_lens ds' -> ZdRepA.dsk_rangesA ds' -> ZdRepA.dsizesA ds' -> ZdRepA.dsk_bytesA ds' ->
  ZdRepA.dsk_invA ds' S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DP DH SH' ZS' SC' AR' PB' EG EW EP EH EB
         ES EWB EPB EHB EBB TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.srep_defA_at_hz.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply ZdLiftKitA.cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split.
  { unfold DS6a.ds6a_headA in *. rewrite EH.
    eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia]. }
  split; [exact PB'|].
  split.
  { unfold ZdRepA.dsk_blocksA, ZdRepA.dsk_boutA, LibRepA.def_blksA in *.
    rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EB, EH. exact BL. }
  split.
  { unfold ZdRepA.dsk_wrA in *. rewrite EW, EP, EB, EH. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegs m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W5 WM)| exact (wr_at_transport psegs m m' _ _ W6 WM)]. }
  split; [unfold ZdRepA.dsk_apartA in *; rewrite EW, EP, EB, EH; exact AP|].
  split; [exact DI' | exact SH'].
Qed.

(** ** one trip on the representation *)

Section Trip.
Context {rc : runConstT}.

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Lemma apr_tripA : forall (TFB : forall fx, @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrSmallApiF6a.tr_flush_bits_run6aF fx)
    (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Q : machine_state -> Prop) za zf hdr (m : mem) L HA pv z X S p gh
    (F : bvmap 5 word) (fc : bv 32) (lo spc bits value : Z)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m ->
  0 <= bits <= 16 -> -2 ^ 31 <= value < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_out X + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.ZdPrimeKit2A.dp_step X bits value) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo spc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> lo + 16 <= spc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + 16 <= spc -> spc <= 2 ^ 47 ->
  (pv >= spc \/ pv + 112 <= spc - 16) -> (S >= spc \/ S + 5968 <= spc - 16) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p >= spc \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) <= spc - 16) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p >= spc \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev X) <= spc - 16) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p >= spc \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head X) <= spc - 16) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p >= spc \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf X) <= spc - 16) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (spc - 16) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf X)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf X)))) ->
  (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S, S + 5968); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf X)); (spc - 16, spc)] m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo spc ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.ZdPrimeKit2A.dp_step X bits value) S p gh ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdPrimeA1.A_DPR_RA) (Z_to_bv 64 spc) x3 x4 y5 y6 y7 (Z_to_bv 64 value)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.ZdPrimeKit2A.dp_put X bits))
                y10 y11 y12 y13 y14 y15 y16 y17
                (Z_to_bv 64 S) (Z_to_bv 64 (S + 5940)) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5936)))
                (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5936)))
                (Z_to_bv 64 bits) y28 y29 y30 x31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdPrimeA1.A_DPR_RA) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  (*                  , zlib 1.4 image: the loop's head is         = + 0x2b4 (1.3.1: + 0x184) and s5 holds the
     granule's shadow address, s6 = 16, s7 = -1 (1.3.1: s5 = 16, s6 = -1, s7 the shadow address) *)
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (* BOTH image: the loop's head is + 0x300; s6 .. s9 hold 16, 30, -1, 31, s5 and s10 the granule's shadow
       address, s11 bits *)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 spc) x3 x4 x5 x6 x7 (Z_to_bv 64 value) x9 x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 S) (Z_to_bv 64 (S + 5940)) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5936)))
             (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 5936)))
             (Z_to_bv 64 bits) x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflatePrime + 0x300)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros TFB RNG Q za zf hdr m L HA pv z X S p gh F fc lo spc bits value
    x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
    SA MI RTC BR VR ROOM ST LIH LSP SPL SPH KV KS KW KP KH KB RIMG RSTK RS RSS RB RBS K.
  pose proof ROOM as ROOM0. unfold ZdPrimeKit2A.dp_step in ROOM.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM
                    & P16 & PIH & P47 & PAM & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & HWR & INS).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof WR as (WRS & WRW & WRP & WRH & WRB & WRV).
  change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (SHV & SHS & SHW & SHP & SHH & SHB0).
  change ZdRepA.DS_SIZE_A with 5968 in SHS.
  pose proof ZS as ZS0. destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof SAM as SAMu. pose proof BAM as BAMu. pose proof STA as STAu. unfold amem_rng in SAMu, BAMu, STAu.
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAMu; unfold SHB, HIGHMEM_LO in SAMu; lia).
  (* the six ranges apart *)
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0. change ZdRepA.DS_SIZE_A with 5968 in AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & AW & AP' & AH & _).
  apply Forall_cons_iff in AV as [AVS AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  apply Forall_cons_iff in AW as [AWP AW]. apply Forall_cons_iff in AW as [AWH AW].
  apply Forall_cons_iff in AW as [AWB _].
  apply Forall_cons_iff in AP' as [APH AP']. apply Forall_cons_iff in AP' as [APB _].
  apply Forall_cons_iff in AH as [AHB _].
  cbn [fst snd] in AVS, AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB, AWP, AWH, AWB, APH, APB, AHB.
  hide AVS. hide AVW. hide AVP. hide AVH. hide AVB. hide ASW. hide ASP. hide ASH. hide ASB. hide AWP. hide AWH. hide AWB.
  hide APH. hide APB. hide AHB. hide KV. hide KS. hide KW. hide KP. hide KH. hide KB. hide SAMu. hide BAMu. hide STAu.
  (* the bit buffer's two cells and their granule's shadow byte *)
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (DSLayout.dsl_bi_buf Segs6a.s6a_segs SL SD SB _ _ _ _ SC) as CBBc.
  pose proof (DSLayout.dsl_bi_valid Segs6a.s6a_segs SL SD SB _ _ _ _ SC) as CBVc.
  cbn [ds_bi_buf ds_bi_valid set_gzhead] in CBBc, CBVc.
  assert (CBB : rw_cells psegs m (S + 5936) [C2 (Z_to_bv 64 (ds_bi_buf X))]).
  { apply rw_of_cell2A; [exact CBBc | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                        | clear - S0; lia | clear - SB0; lia]. }
  assert (CBV : rw_cells psegs m (S + 5940) [C4 (Z_to_bv 64 (ds_bi_valid X))]).
  { apply A_ckitF.rw_of_cell4; [exact CBVc | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  assert (SHZ : u8ro psegs m (shadow_of (S + 5936)) (repeat (Z_to_bv 8 0) 1)).
  { pose proof (ShadowKitA.shz0_sub psegs m S 5968 (S + 5936) 8 ltac:(clear - S0; lia) ltac:(clear; lia) ltac:(clear; lia)
                  ltac:(clear; lia) ltac:(clear - SB0; lia) SHS) as H8.
    unfold shz0 in H8. rewrite (A_dkitF.nshz_al (S + 5936) 8) in H8 by (clear - S8 S0; Z.div_mod_to_equations; lia).
    exact H8. }
  assert (RBB : rng RNG (S + 5936) 8) by (eapply rng_sub; [exact RS | clear; lia | clear; lia]).
  assert (RSH : rng RNG (shadow_of (S + 5936)) 1).
  { eapply rng_sub; [exact RSS | |]; unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
      clear - S0 S8; Z.div_mod_to_equations; lia. }
  assert (DJ : S + 5944 <= shadow_of (S + 5936) \/ shadow_of (S + 5936) + 1 <= S + 5936).
  { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unhide SAMu. clear - SAMu SB0.
    unfold SHB, HIGHMEM_LO in SAMu. Z.div_mod_to_equations. lia. }
  (* the trip's two stores *)
  eapply (ZdPrimeA1W.apr_iterA RNG Q m F fc x1 (Z_to_bv 64 spc) x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17
            x28 x29 x30 x31 S bits value (ds_bi_valid X) (ds_bi_buf X) (ZdPrimeKit2A.dp_put X bits)
            RIMG RBB RSH MI BR VR ltac:(clear - S0; lia) S8 ltac:(clear - SB0; lia) DJ BVR BBR
            ltac:(unfold ZdPrimeKit2A.dp_put; reflexivity) CBB CBV SHZ).
  intros m1 a1' a2' MI1 MU1 WM1 CBB1 CBV1.
  apply rw2_cellA in CBB1. apply ZdDeflRepA.rw4_cellA in CBV1.
  (* the scalars of dp_mid at m1: two fields stored, the rest untouched *)
  assert (SCM : DS6a.ds6a_scalars m1 S p (set_gzhead (ZdPrimeKit2A.dp_mid X bits value) gh)).
  { change (dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead X gh)) in SC.
    change (dsl_scalars Segs6a.s6a_segs SL SD SB m1 S p (set_gzhead (ZdPrimeKit2A.dp_mid X bits value) gh)).
    unfold dsl_scalars in *.
    eapply ZdLiftKitA.fields_updA; [exact SC | reflexivity |].
    intros k o wd v v' HL HV HV' C.
    do 60 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ exact CBB1 | exact CBV1
                   | apply (ZdLiftKitA.cell_munchA _ _ m m1 _ _ _ C MU1);
                     [ cbn [disjoint_from]; clear; repeat split; lia | clear - S0; lia | clear - S0 S47; cbn; lia ] ]
           | ]).
    destruct k; cbn in HL; discriminate. }
  assert (DT : disjoint_from [(S + 5936, S + 5938); (S + 5940, S + 5944)] (S + 212) 5669)
    by (cbn [disjoint_from]; clear; repeat split; lia).
  assert (AR1 : DS6a.ds6a_arrays m1 S X)
    by exact (ZdLiftKitA.arrays_agreeA _ m m1 S X AR (ZdLiftKitA.munch_agreeA _ m m1 MU1) (ZdLiftKitA.disj_frA _ _ _ DT)
                ltac:(clear - S0; lia) ltac:(clear - SB0; lia)).
  assert (PB1 : DS6a.ds6a_pendA m1 p X).
  { apply (ZdLiftKitA.pend_agreeA _ m m1 p X S PB (ZdLiftKitA.munch_agreeA _ m m1 MU1)); [| exact DI].
    apply ZdLiftKitA.disj_frA. cbn [disjoint_from]. unhide ASB. clear - ASB; repeat split; lia. }
  pose proof (wr_at_transport psegs m m1 _ _ WRS WM1) as WRS1.
  pose proof (wr_at_transport psegs m m1 _ _ WRB WM1) as WRB1.
  assert (MS1 : MemRel.mapped m1 S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS1 | right; exact SIH]).
  assert (MB1 : MemRel.mapped m1 (p_pending_buf p) (arr_len (ds_pending_buf X))) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRB1 | right; exact BIH]).
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 5936, S + 5938); (S + 5940, S + 5944)] x).
  { intros x Hx. cbn [outside]. unhide SAMu. clear - Hx SAMu. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
  assert (SZ1 : shz0 psegs m1 S 5968)
    by exact (A_u32.shz0_munch psegs _ m m1 S 5968 ltac:(clear - S0; lia) ltac:(clear - SB0; lia) ltac:(clear; lia)
                BAND1 SHS MU1).
  assert (SZB1 : shz0 psegs m1 (p_pending_buf p) (arr_len (ds_pending_buf X)))
    by exact (A_u32.shz0_munch psegs _ m m1 (p_pending_buf p) (arr_len (ds_pending_buf X)) ltac:(clear - BIH; lia) ltac:(clear - B47; lia)
                ltac:(rewrite EBL, ELB; pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits X - 1)); lia) BAND1 SHB0 MU1).
  assert (RT1 : rt_cellsA m1).
  { apply (ZdLiftKit3A.rt_cellsA_eq_on m _ RTC). intros xx Hxx. apply MU1. cbn [outside].
    clear - Hxx SIH S0. repeat split; try exact I; lia. }
  pose proof (A_dkitF.stk_wmonoA m m1 lo spc ST LIH WM1) as ST1.
  assert (MF1 : MemRel.mapped m1 (spc - 16) 16) by (apply (A_dkitF.stk_mappedA m1 lo spc); [exact ST1 | exact LIH | lia | lia]).
  (* the flush's premises *)
  assert (BVM : 0 <= ds_bi_valid (ZdPrimeKit2A.dp_mid X bits value) <= 16).
  { destruct (ZdPrimeKit2A.dp_put_range X bits ltac:(lia) ltac:(lia)) as (PR1 & PR2). unfold Buf_size in PR1.
    cbn [ds_bi_valid ZdPrimeKit2A.dp_mid set_bi_valid]; lia. }
  assert (BBM : 0 <= ds_bi_buf (ZdPrimeKit2A.dp_mid X bits value) < 2^16).
  { cbn [ds_bi_buf ZdPrimeKit2A.dp_mid set_bi_valid set_bi_buf]. apply ZdPrimeKit2A.lor16; [lia|].
    unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  pose proof (ZdPrimeKit2A.flush_inv (ZdPrimeKit2A.dp_mid X bits value) BVM BBM) as FI. cbv zeta in FI.
  destruct FI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & FPN & _).
  cbn [ds_pending ZdPrimeKit2A.dp_mid set_bi_valid set_bi_buf] in FPN.
  assert (PBLe : arr_len (ds_pending_buf X) = ds_pending_buf_size X) by (rewrite EBL, EPBS; reflexivity).
  assert (ELM : arr_len (ds_pending_buf (set_gzhead (ZdPrimeKit2A.dp_mid X bits value) gh)) = arr_len (ds_pending_buf X))
    by reflexivity.
  (* _tr_flush_bits *)
  apply (ZdPrimeA2.tr_flush_bits_siteA TFB RNG Q m1 F fc (Z_to_bv 64 ZdPrimeA1.A_DPR_RA) spc S p
           (set_gzhead (ZdPrimeKit2A.dp_mid X bits value) gh)
           x3 x4 x5 x6 x7 (Z_to_bv 64 value) (Z_to_bv 64 (ZdPrimeKit2A.dp_put X bits)) a1' a2' x13 x14 x15 x16 x17
           (Z_to_bv 64 S) (Z_to_bv 64 (S + 5940)) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 (shadow_of (S + 5936)))
           (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31) (Z_to_bv 64 (shadow_of (S + 5936)))
           (Z_to_bv 64 bits) x28 x29 x30 x31
           SCM AR1 TL PB1 MS1 MB1 ltac:(clear - S0; lia) S8 ltac:(clear - SB0; lia) ltac:(clear - BIH; lia)
           ltac:(rewrite ELM; clear - B47; lia)
           ltac:(rewrite ELM, PBLe, EPBS, ELB; pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits X - 1)); lia)
           ltac:(rewrite ELM; unhide ASB; clear - ASB; lia) ltac:(clear - WIH; lia) ltac:(rewrite PS; exact PV0)
           ltac:(rewrite PS; exact PV8) BVM BBM
           ltac:(rewrite ELM; cbn [ds_pending set_gzhead ZdPrimeKit2A.dp_mid set_bi_valid set_bi_buf]; clear - POP POR PBLe ROOM RG;
                 unfold ZdRepA.dsk_rangesA in RG; lia)
           ltac:(rewrite ELM, ZdPrimeKit2A.gz_flush; cbn [ds_pending set_gzhead]; clear - FPN POP PBLe ROOM POR; lia)
           SZ1 SZB1 SAM BAM MF1
           ltac:(unhide KS; clear - KS; lia) ltac:(rewrite ELM; unhide KB; clear - KB; lia) SPL SPH RT1 MI1
           ltac:(vm_compute; reflexivity) RIMG RSTK RS
           ltac:(rewrite (A_dkitF.nshz_al S 5968) by (clear - S8 S0; lia); exact RSS) RB RBS).
  intros m2 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 MU2 GR2 MI2 SC2 AR2 TL2 PB2 EL2.
  pose proof (ShadowKitA.wmono_grow psegs m1 m2 GR2) as WM2.
  rewrite ZdPrimeKit2A.gz_flush in SC2, AR2, TL2, PB2, EL2.
  fold (ZdPrimeKit2A.dp_step X bits value) in SC2, AR2, TL2, PB2, EL2.
  apply ZdResetA5.arrays_gzA in AR2. apply ZdResetA5.pendA_gzA in PB2. change (tree_lens (ZdPrimeKit2A.dp_step X bits value)) in TL2.   (* ZdResetU.tree_lens_gz, by conversion *)
  (* m -> m2 in one write set *)
  assert (MUA : munch [(S, S + 5968); ((p_pending_buf p), (p_pending_buf p) + (arr_len (ds_pending_buf X))); (spc - 16, spc)] m m2).
  { apply (munch_trans _ m m1 m2).
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. destruct Hx as (H1 & _).
      repeat split; try exact I; lia.
    - exact MU2. }
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WMA.
  destruct (dp_step_invA X S p bits value RG DZ BY DI BR ROOM)
    as (RG' & DZ' & DB' & DI' & EG & EW & EP & EH & ELN & ES & EWB & EPB & EHB & EBB & _).
  assert (BANDA : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 5968); ((p_pending_buf p), (p_pending_buf p) + (arr_len (ds_pending_buf X))); (spc - 16, spc)] x).
  { intros x Hx. cbn [outside]. unhide SAMu. unhide BAMu. clear - Hx SAMu BAMu SPL. unfold SHB, HIGHMEM_LO in *.
    repeat split; try exact I; lia. }
  assert (SH2 : ZdRepA.dsk_shA m2 (ZdPrimeKit2A.dp_step X bits value) S p).
  { apply (ZdLiftKitA.dsk_shA_munchA m m2 _ X _ S p SH MUA BANDA DI DZ);
      [rewrite EW; reflexivity | rewrite EP; reflexivity | rewrite EH; reflexivity | exact ELN]. }
  assert (ZS2 : ZRepA.zsrepA ZdRepA.zmsg_defA za zf m2 pv S z).
  { eapply ZdLiftKitA.zsrep_munchA; [exact ZS | exact MUA | exact WMA |].
    cbn [disjoint_from]. unhide AVS. unhide AVB. unhide KV. clear - AVS AVB KV. repeat split; lia. }
  pose proof (A_dkitF.stk_wmonoA m1 m2 lo spc ST1 LIH WM2) as ST2.
  assert (RT2 : rt_cellsA m2).
  { apply (ZdLiftKit3A.rt_cellsA_eq_on m _ RTC). intros xx Hxx. apply MUA. cbn [outside].
    clear - Hxx SIH BIH S0 SPL. unfold HIGHMEM_LO in SPL. repeat split; try exact I; lia. }
  apply (K m2 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 MUA WMA MI2 RT2 ST2).
  eapply (srep_upd_fbA za zf hdr m m2 L HA pv z z X (ZdPrimeKit2A.dp_step X bits value) S p gh _ SA MUA WMA).
  - cbn [disjoint_from]. unhide ASW. unhide AWB. unhide KW. clear - ASW AWB KW. repeat split; lia.
  - cbn [disjoint_from]. unhide ASP. unhide APB. unhide KP. clear - ASP APB KP. repeat split; lia.
  - cbn [disjoint_from]. unhide ASH. unhide AHB. unhide KH. clear - ASH AHB KH. repeat split; lia.
  - exact SH2.
  - exact ZS2.
  - exact SC2.
  - exact AR2.
  - exact PB2.
  - exact EG.
  - exact EW.
  - exact EP.
  - exact EH.
  - exact ELN.
  - exact ES.
  - exact EWB.
  - exact EPB.
  - exact EHB.
  - exact EBB.
  - exact TL2.
  - exact RG'.
  - exact DZ'.
  - exact DB'.
  - exact DI'.
Qed.

End Trip.
