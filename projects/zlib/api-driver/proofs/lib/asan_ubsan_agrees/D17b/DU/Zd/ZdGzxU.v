(*              (Part D, E15 M5 / E7g,           ), on E15 r2's W1 / W3 (2^64 bounds, per-cell gzx_apart): the header
   record in D6U's terms at deflate()'s entry, from M1's TREP_GZ_HDR and E7.0f r12 / r12b's premises:
   - W1's cells ([gzx_cells_of_trep]) from TREP_GZ_HDR (its bounds give r2's 2^64 ones) and r12's NUL / extra_len facts;
   - W3's apartness ([gzx_apart6u_frame], deflate_run6ug's premise) from r12b's frame premise at the concrete trep
     (the one-byte-change argument, [gzx_frame_out]); [gzx_apart_of] / [gzx_apart6u_of] are the same from a gzrec_fp
     premise instead.
   The struct's cells come from TREP_GZ_HDR's ro_cells (CellBridge.ro_cells_C4_cell / C8); a buffer's bytes from
   hdr_buf's ro_cells (ZdDeflRepU.bytes_at_cells); name / comment up to and with their NUL ([dd_nul_lt]). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZtGzHdrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymAux DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u Defl6uApi Defl6x_1 Defl6xApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdDeflRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a 4-byte field read as its low 32 bits, an 8-byte one as itself *)
Lemma dd_ro4 : forall (m : mem) a v, ro_cells psegs m a [C4 (Z_to_bv 64 v)] ->
  MemRel.cell Segs6u.s6u_segs m a 4 (v mod 2 ^ 32).
Proof.
  intros m a v H. apply CellBridge.ro_cells_C4_cell in H. unfold Segs6u.s6u_segs.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod by (apply Z.pow_nonzero; lia).
  rewrite Z.mod_mod_divide; [reflexivity | exists (2 ^ 32); reflexivity].
Qed.

Lemma dd_ro8 : forall (m : mem) a v, ro_cells psegs m a [C8 (Z_to_bv 64 v)] -> MemRel.cell Segs6u.s6u_segs m a 8 v.
Proof.
  intros m a v H. apply CellBridge.ro_cells_C8_cell in H. unfold Segs6u.s6u_segs.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

(** a header buffer's bytes as D6U's byte cells *)
Lemma dd_ro_bytes : forall (m : mem) p (l : list Z), ro_cells psegs m p [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes l] ->
  MemRel.cells Segs6u.s6u_segs m p 1 1 (zlength l) (buf_get l).
Proof.
  intros m p l H. apply ro_cells_bytes_at in H. cbn [cells_bytes cbytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes] in H. rewrite app_nil_r in H.
  exact (ZdDeflRepU.bytes_at_cells m p l H).
Qed.

(** a string that carries its NUL is longer than its NUL index *)
Lemma dd_nul_lt : forall l, In 0 l -> (Defl6x_1.nul_len l < length l)%nat.
Proof.
  induction l as [|b l IH]; intros H; [destruct H|]. cbn [Defl6x_1.nul_len length].
  destruct (Z.eqb_spec b 0) as [E|E]; [lia|].
  destruct H as [H|H]; [exfalso; apply E; exact H|]. specialize (IH H). lia.
Qed.

Lemma dd_ptr_range : forall (m : mem) p o, hdr_buf m p o -> 0 <= p < 2 ^ 64.
Proof.
  intros m p [l|] H; cbn [hdr_buf] in H; assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity;
    [destruct H as (H1 & H2 & _); lia | subst p; lia].
Qed.

(** W1's record premise at deflate()'s entry.           W1's bounds are 2 ^ 64, which TREP_GZ_HDR gives by itself
    (the struct below 2 ^ 64 - 2 ^ 8, each buffer's end below 2 ^ 64), so the r1 premise gzrec_below .. top with
    top <= 2 ^ 63 is gone *)
Theorem gzx_cells_of_trep : forall (m : mem) t LA HA id G, trep m t LA HA -> 0 < id -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall l, gzh_name g = Some l -> In 0 l) -> (forall l, gzh_comment g = Some l -> In 0 l) ->
  (forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l) ->
  exists E N C, Defl6x_1.gzx_cells m G E N C g
    /\ obuf_ptr HA (hkey id 1) (gzh_extra g) E /\ obuf_ptr HA (hkey id 2) (gzh_name g) N
    /\ obuf_ptr HA (hkey id 3) (gzh_comment g) C.
Proof.
  intros m t LA HA id G TR Pid HG g NN NC XL.
  destruct (trep_gz_hdr_ok m t LA HA id G TR Pid HG) as (G0 & G8 & G256 & ex & nm & cm & R1 & R2 & R3 & R4 & R5 & R6 & R7
    & R8 & HE & HN & HC & PE & PN & PC & T1 & T2 & T3 & T4 & T5).
  fold g in R1, R2, R3, R5, R8, HE, HN, HC, PE, PN, PC, T1, T2, T3, T4, T5.
  pose proof (dd_ptr_range m ex _ HE) as Rex. pose proof (dd_ptr_range m nm _ HN) as Rnm.
  pose proof (dd_ptr_range m cm _ HC) as Rcm.
  assert (P16 : 2 ^ 16 = 65536) by reflexivity. assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  assert (P63 : 2 ^ 63 = 9223372036854775808) by reflexivity.
  assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity.   (*           W1's bounds are 2 ^ 64 *)
  assert (P8 : 2 ^ 8 = 256) by reflexivity.
  exists ex, nm, cm. split; [| split; [exact PE | split; [exact PN | exact PC]]].
  unfold Defl6x_1.gzx_cells.
  split; [lia|]. split; [lia|]. split; [exact G8|].
  split; [pose proof (dd_ro4 m _ _ R1) as X; rewrite Z.add_0_r in X; exact X|]. split; [lia|].
  split; [exact (dd_ro8 m _ _ R2)|]. split; [exact T1|].
  split; [exact (dd_ro4 m _ _ R3)|].
  split; [exact (dd_ro8 m _ _ R4)|]. split; [exact Rex|].
  split; [pose proof (dd_ro4 m _ _ R5) as X; rewrite Z.mod_small in X by lia; exact X|]. split; [lia|].
  split; [exact (dd_ro8 m _ _ R6)|]. split; [exact Rnm|].
  split; [exact (dd_ro8 m _ _ R7)|]. split; [exact Rcm|].
  split; [exact (dd_ro4 m _ _ R8)|]. split; [lia|].
  split; [| split].
  - unfold Defl6x_1.gzx_buf. revert HE PE. destruct (gzh_extra g) as [l|] eqn:Ex; intros HE PE;
      cbn [hdr_buf] in HE; cbn [obuf_ptr] in PE; cbv iota; [| exact HE].
    destruct HE as (P0 & Btop & RC & BR).
    pose proof (XL l eq_refl) as Xl.
    split; [exact P0|]. split; [unfold zlength in Xl; lia|]. split.
    + intros i Hi. exact (dd_ro_bytes m ex l RC i ltac:(lia)).
    + intros i Hi. unfold buf_get. apply (proj1 (Forall_forall _ _) BR). apply nth_In. unfold zlength in Xl. lia.
  - unfold Defl6x_1.gzx_str. revert HN PN. destruct (gzh_name g) as [l|] eqn:En; intros HN PN;
      cbn [hdr_buf] in HN; cbn [obuf_ptr] in PN; cbv iota; [| exact HN].
    destruct HN as (P0 & Btop & RC & BR).
    pose proof (dd_nul_lt l (NN l eq_refl)) as Nl.
    split; [exact P0|]. split; [lia|]. split.
    + intros i Hi. exact (dd_ro_bytes m nm l RC i ltac:(unfold zlength; lia)).
    + intros i Hi. unfold buf_get. apply (proj1 (Forall_forall _ _) BR). apply nth_In. lia.
  - unfold Defl6x_1.gzx_str. revert HC PC. destruct (gzh_comment g) as [l|] eqn:Ec; intros HC PC;
      cbn [hdr_buf] in HC; cbn [obuf_ptr] in PC; cbv iota; [| exact HC].
    destruct HC as (P0 & Btop & RC & BR).
    pose proof (dd_nul_lt l (NC l eq_refl)) as Nl.
    split; [exact P0|]. split; [lia|]. split.
    + intros i Hi. exact (dd_ro_bytes m cm l RC i ltac:(unfold zlength; lia)).
    + intros i Hi. unfold buf_get. apply (proj1 (Forall_forall _ _) BR). apply nth_In. lia.
Qed.

(** ** W2's gzindex premises from HDRP (E7.0f r12's premise): HDRP's NUL-free length is W1's nul_len *)
Lemma dd_hstrlen_nul : forall l, DeflateHdrpDef.hstrlen l = Defl6x_1.nul_len l.
Proof.
  induction l as [|c r IH]; [reflexivity|]. cbn [DeflateHdrpDef.hstrlen Defl6x_1.nul_len]. rewrite IH. reflexivity.
Qed.

Lemma gzx_name_idx : forall gzh ds, DeflateHdrpDef.HDRP gzh ds -> ds_status ds = NAME_STATE ->
  forall l, gzh_name gzh = Some l -> 0 <= ds_gzindex ds <= Z.of_nat (Defl6x_1.nul_len l).
Proof.
  intros gzh ds (_ & _ & _ & HN & _) St l El. specialize (HN St). rewrite El in HN.
  cbn [DeflateHdrpDef.hstr_ok] in HN. rewrite <- dd_hstrlen_nul. exact HN.
Qed.

Lemma gzx_comment_idx : forall gzh ds, DeflateHdrpDef.HDRP gzh ds -> ds_status ds = COMMENT_STATE ->
  forall l, gzh_comment gzh = Some l -> 0 <= ds_gzindex ds <= Z.of_nat (Defl6x_1.nul_len l).
Proof.
  intros gzh ds (_ & _ & _ & _ & HC) St l El. specialize (HC St). rewrite El in HC.
  cbn [DeflateHdrpDef.hstr_ok] in HC. rewrite <- dd_hstrlen_nul. exact HC.
Qed.

Lemma gzx_extra_idx : forall gzh ds, DeflateHdrpDef.HDRP gzh ds -> ds_status ds = EXTRA_STATE ->
  forall l, gzh_extra gzh = Some l -> 0 <= ds_gzindex ds <= Z.land (gzh_extra_len gzh) 65535.
Proof. intros gzh ds (_ & _ & HX & _) St l El. specialize (HX St). rewrite El in HX. exact HX. Qed.

(** ** W1's apartness premise at deflate()'s entry, from r12b's (DRAFT: RULING PENDING) *)

Section Apart.
Context {rc : runConstT}.

(** a byte below ATOP and outside the stream, its blocks and the output buffer is outside every region deflate writes
    (Defl6x_1.gzx_regions at the call's D6U pointers), by srep_at's grants (the pattern of ZdDeflRepU.zrh6u_of_srep_at) *)
Lemma gzx_out_regions : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv a,
  ZdRepU.srep_at m L HA pv z ds S p gh -> lo + 528 <= bv_unsigned sp ->
  ~ (lo <= a < bv_unsigned sp) -> ~ LibRepP.fp_strm pv a -> ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a ->
  ~ (outp - 1 <= a < outp + cap) ->
  ~ MemRel.in_franges (Defl6x_1.gzx_regions S p (ZdDeflRepU.zp_of inp outp resv)
                         (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp)) a.
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv a SA SPL HA0 NV NB NO.
  destruct SA as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI).
  destruct DZ as (WB & HB & EWS & EWM & EHS & EHM & EHSH & ELB & EWIN & LW & LP & LH & LB & EPBS).
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  rewrite LW in GW. rewrite LP in GP. rewrite LH in GH. rewrite LB in GB.
  replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in GB by lia.
  unfold DS6u.ds6u_SIZE in GS.
  rewrite (ZdDeflRepU.def_blks_in ds bw bp bh bb EBW EBP EBH EBB) in NB.
  set (ids := [ds_self_blk ds; bw; bp; bh; bb]) in *.
  destruct (ZdDeflRepU.grant_in_blk L ids (ds_self_blk ds) S 5968 (in_eq _ _) GS) as (_ & _ & _ & _ & _ & FS).
  destruct (ZdDeflRepU.grant_in_blk L ids bw (DSLayout.p_window p) (2 * ds_w_size ds) (in_cons _ _ _ (in_eq _ _)) GW)
    as (_ & _ & _ & _ & _ & FW).
  destruct (ZdDeflRepU.grant_in_blk L ids bp (DSLayout.p_prev p) (2 * ds_w_size ds)
              (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))) GP) as (_ & _ & _ & _ & _ & FP).
  destruct (ZdDeflRepU.grant_in_blk L ids bh (DSLayout.p_head p) (2 * ds_hash_size ds)
              (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))) GH) as (_ & _ & _ & _ & _ & FH).
  destruct (ZdDeflRepU.grant_in_blk L ids bb (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4)
              (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))) GB) as (_ & _ & _ & _ & _ & FB).
  unfold Defl6x_1.gzx_regions, Defl6uApi.DEFL_K6u, Defl6uApi.DEFL_FR6u, DS6.ds6_SIZE, zsl_SIZE, ZdDeflRepU.zp_of.
  cbn [MemRel.in_franges zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call
       cs_out_rev cs_avail_out zc_avail_out length Z.of_nat Z.add].
  intros [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]].
  - lia.
  - exact (NB (FS a ltac:(lia))).
  - exact (NB (FW a H)).
  - exact (NB (FP a H)).
  - exact (NB (FH a H)).
  - exact (NB (FB a H)).
  - apply NV. unfold LibRepP.fp_strm. rewrite <- PS. cbn. lia.
  - apply NO. lia.
Qed.

(** W1's gzx_apart for the record of header id [id] at G, given r12b's premises at the call *)
Theorem gzx_apart_of : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv t id G E N C,
  ZdRepU.srep_at m L HA pv z ds S p gh -> lo + 528 <= bv_unsigned sp -> ATOP <= lo ->
  0 < id -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l) ->
  (forall l, gzh_name g = Some l -> In 0 l) -> (forall l, gzh_comment g = Some l -> In 0 l) ->
  obuf_ptr HA (hkey id 1) (gzh_extra g) E -> obuf_ptr HA (hkey id 2) (gzh_name g) N ->
  obuf_ptr HA (hkey id 3) (gzh_comment g) C ->
  gzrec_below t HA id ATOP ->
  (forall a, gzrec_fp t HA id a ->
     ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a /\ ~ (outp - 1 <= a < outp + cap)) ->
  Defl6x_1.gzx_apart S p (ZdDeflRepU.zp_of inp outp resv)
    (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp) G E N C g.
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv t id G E N C SA SPL ATL Pid HG g XL NN NC PE PN PC
    (BS & BE & BN & BC) AP.
  assert (OUT : forall a, gzrec_fp t HA id a -> a < ATOP ->
     ~ MemRel.in_franges (Defl6x_1.gzx_regions S p (ZdDeflRepU.zp_of inp outp resv)
                            (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp)) a).
  { intros a F Ha. destruct (AP a F) as (A1 & A2 & A3). exact (gzx_out_regions m L HA pv z ds S p gh inb inp outp cap lo sp
      resv a SA SPL ltac:(lia) A1 A2 A3). }
  pose proof (BS G HG) as B80. change (Z.of_N SIZEOF_gz_header) with 80 in B80.
  unfold Defl6x_1.gzx_apart. split; [| split; [| split]].
  - (*          (D): per read cell, from the whole 80 bytes (       's rcells_of80) *)
    apply Defl6x_1.rcells_of80.
    intros x Hx. apply OUT; [| lia]. split; [exact Pid|]. exists G. split; [exact HG|]. cbv zeta. left.
    change (Z.of_N SIZEOF_gz_header) with 80. exact Hx.
  - intros EN x Hx. revert PE. destruct (gzh_extra g) as [l|] eqn:Ex; intros PE; cbn [obuf_ptr] in PE;
      [| exfalso; exact (EN PE)].
    pose proof (XL l eq_refl) as Xl. pose proof (BE l E Ex PE) as Bt. unfold zlength in Xl.
    apply OUT; [| lia]. split; [exact Pid|]. exists G. split; [exact HG|]. cbv zeta. right; left.
    exists l, E. split; [exact Ex|]. split; [exact PE| lia].
  - intros l En x Hx. rewrite En in PN. cbn [obuf_ptr] in PN.
    pose proof (dd_nul_lt l (NN l En)) as Nl. pose proof (BN l N En PN) as Bt.
    apply OUT; [| lia]. split; [exact Pid|]. exists G. split; [exact HG|]. cbv zeta. right; right; left.
    exists l, N. split; [exact En|]. split; [exact PN| lia].
  - intros l Ec x Hx. rewrite Ec in PC. cbn [obuf_ptr] in PC.
    pose proof (dd_nul_lt l (NC l Ec)) as Nl. pose proof (BC l C Ec PC) as Bt.
    apply OUT; [| lia]. split; [exact Pid|]. exists G. split; [exact HG|]. cbv zeta. right; right; right.
    exists l, C. split; [exact Ec|]. split; [exact PC| lia].
Qed.

(** ** E7.0f r12b's frame premise (                   , the abstract form): a byte the representation pins lies
    outside every region it does not read. If it were inside, change that one byte: the premise keeps trep, which reads
    the same value there, a contradiction *)

Lemma dd_outside_dec : forall W x, outside W x \/ ~ outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|N]; [| right; intros [_ O']; exact (N O')].
  destruct (Z_le_gt_dec lo x) as [L1|L1]; [destruct (Z_lt_ge_dec x hi) as [L2|L2]|].
  - right. intros [C _]. apply C. lia.
  - left. split; [lia| exact O].
  - left. split; [lia| exact O].
Qed.

Lemma dd_frame_pin : forall (m : mem) W (P : mem -> Prop) x (b : byte),
  (forall m' : mem, munch W m m' -> P m') -> (forall m' : mem, P m' -> mrd psegs m' (wa x) = Some b) ->
  0 <= x < 2 ^ 64 -> outside W x.
Proof.
  intros m W P x b HF HP Hx. destruct (dd_outside_dec W x) as [O|N]; [exact O|]. exfalso.
  pose (b' := if Z.eqb (bv_unsigned b) 0 then Z_to_bv 8 1 else Z_to_bv 8 0).
  pose (m' := fun y : word => if Z.eqb (bv_unsigned y) x then Some b' else m y).
  assert (MU : munch W m m').
  { intros y Oy. unfold m'. destruct (Z.eqb_spec (bv_unsigned y) x) as [E|E]; [| reflexivity].
    exfalso. apply N. rewrite <- E. exact Oy. }
  pose proof (HP m' (HF m' MU)) as R. unfold mrd, m' in R. cbv beta in R. rewrite (wa_unsigned x Hx), Z.eqb_refl in R.
  cbv iota in R. injection R as R. apply (f_equal (@bv_unsigned 8)) in R. unfold b' in R. revert R.
  destruct (Z.eqb_spec (bv_unsigned b) 0) as [E|E]; intros R.
  - rewrite E in R. change (1 = 0) in R. discriminate R.
  - change (0 = bv_unsigned b) in R. apply E. symmetry. exact R.
Qed.

Lemma dd_frame_cell : forall (m : mem) W (P : mem -> Prop) a c,
  (forall m' : mem, munch W m m' -> P m') -> P m -> (forall m' : mem, P m' -> ro_cells psegs m' a [c]) ->
  forall i, (i < length (cbytes c))%nat -> outside W (a + Z.of_nat i).
Proof.
  intros m W P a c HF Pm HP i Hi.
  assert (Hi' : (i < length (cells_bytes [c]))%nat) by (cbn [cells_bytes]; rewrite app_nil_r; exact Hi).
  destruct (nth_error (cells_bytes [c]) i) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
  pose proof (ro_cells_bytes_at _ _ _ _ (HP m Pm)) as (A0 & A1 & _).
  apply (dd_frame_pin m W P (a + Z.of_nat i) b HF); [| lia].
  intros m' Pm'. destruct (ro_cells_bytes_at _ _ _ _ (HP m' Pm')) as (_ & _ & R). rewrite (R i Hi'). exact Eb.
Qed.

(** the pointer a header field holds, as the table files it *)
Definition dd_ptr (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Z :=
  match o with None => 0 | Some _ => match HA key with Some p => p | None => 0 end end.
Lemma dd_ptr_eq : forall HA key o p, obuf_ptr HA key o p -> p = dd_ptr HA key o.
Proof. intros HA key [l|] p H; cbn [obuf_ptr dd_ptr] in *; [rewrite H; reflexivity | exact H]. Qed.

(** W1's record: the eight cells it reads and its three buffers lie outside every region trep does not read *)
Theorem gzx_frame_out : forall (m : mem) t LA HA W id G,
  trep m t LA HA -> (forall m' : mem, munch W m m' -> trep m' t LA HA) -> 0 < id -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall off w i, In (off, w) [(0, 4); (8, 8); (20, 4); (24, 8); (32, 4); (40, 8); (56, 8); (68, 4)] -> 0 <= i < w ->
     outside W (G + off + i))
  /\ (forall l p, gzh_extra g = Some l -> HA (hkey id 1) = Some p -> forall i, 0 <= i < Z.of_nat (length l) ->
        outside W (p + i))
  /\ (forall l p, gzh_name g = Some l -> HA (hkey id 2) = Some p -> forall i, 0 <= i < Z.of_nat (length l) ->
        outside W (p + i))
  /\ (forall l p, gzh_comment g = Some l -> HA (hkey id 3) = Some p -> forall i, 0 <= i < Z.of_nat (length l) ->
        outside W (p + i)).
Proof.
  intros m t LA HA W id G TR HF Pid HG g.
  assert (GET : forall m', trep m' t LA HA ->
    ro_cells psegs m' (G + 0) [C4 (Z_to_bv 64 (gzh_text g))]
    /\ ro_cells psegs m' (G + 8) [C8 (Z_to_bv 64 (gzh_time g))]
    /\ ro_cells psegs m' (G + 20) [C4 (Z_to_bv 64 (gzh_os g))]
    /\ ro_cells psegs m' (G + 24) [C8 (Z_to_bv 64 (dd_ptr HA (hkey id 1) (gzh_extra g)))]
    /\ ro_cells psegs m' (G + 32) [C4 (Z_to_bv 64 (gzh_extra_len g))]
    /\ ro_cells psegs m' (G + 40) [C8 (Z_to_bv 64 (dd_ptr HA (hkey id 2) (gzh_name g)))]
    /\ ro_cells psegs m' (G + 56) [C8 (Z_to_bv 64 (dd_ptr HA (hkey id 3) (gzh_comment g)))]
    /\ ro_cells psegs m' (G + 68) [C4 (Z_to_bv 64 (gzh_hcrc g))]
    /\ hdr_buf m' (dd_ptr HA (hkey id 1) (gzh_extra g)) (gzh_extra g)
    /\ hdr_buf m' (dd_ptr HA (hkey id 2) (gzh_name g)) (gzh_name g)
    /\ hdr_buf m' (dd_ptr HA (hkey id 3) (gzh_comment g)) (gzh_comment g)).
  { intros m' T'. destruct (trep_gz_hdr_ok m' t LA HA id G T' Pid HG) as (_ & _ & _ & ex & nm & cm & R1 & R2 & R3 & R4 & R5
      & R6 & R7 & R8 & HE & HN & HC & PE & PN & PC & _).
    rewrite (dd_ptr_eq _ _ _ _ PE) in R4, HE. rewrite (dd_ptr_eq _ _ _ _ PN) in R6, HN.
    rewrite (dd_ptr_eq _ _ _ _ PC) in R7, HC.
    exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj HE (conj HN HC)))))))))). }
  assert (FLD : forall a c, (forall m', trep m' t LA HA -> ro_cells psegs m' a [c]) -> (length (cbytes c) = 4 \/ length (cbytes c) = 8)%nat ->
     forall w i, Z.of_nat (length (cbytes c)) = w -> 0 <= i < w -> outside W (a + i)).
  { intros a c HP Lc w i Ew Hi. pose proof (dd_frame_cell m W (fun m' => trep m' t LA HA) a c HF TR HP (Z.to_nat i)
      ltac:(lia)) as O. rewrite Z2Nat.id in O by lia. exact O. }
  assert (BUF : forall o p l, (forall m', trep m' t LA HA -> hdr_buf m' p o) -> o = Some l ->
     forall i, 0 <= i < Z.of_nat (length l) -> outside W (p + i)).
  { intros o p l HP Eo i Hi. subst o.
    assert (HP' : forall m', trep m' t LA HA -> ro_cells psegs m' p [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes l])
      by (intros m' T'; pose proof (HP m' T') as H; cbn [hdr_buf] in H; exact (proj1 (proj2 (proj2 H)))).
    pose proof (ro_cells_bytes_at _ _ _ _ (HP' m TR)) as (A0 & A1 & _).
    cbn [cells_bytes cbytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes] in A1. rewrite app_nil_r, length_map in A1.
    destruct (nth_error (cells_bytes [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes l]) (Z.to_nat i)) as [b|] eqn:Eb.
    2:{ apply nth_error_None in Eb. cbn [cells_bytes cbytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes] in Eb. rewrite app_nil_r, length_map in Eb. lia. }
    apply (dd_frame_pin m W (fun m' => trep m' t LA HA) (p + i) b HF); [| lia].
    intros m' T'. destruct (ro_cells_bytes_at _ _ _ _ (HP' m' T')) as (_ & _ & R).
    replace (p + i) with (p + Z.of_nat (Z.to_nat i)) by lia. rewrite R; [exact Eb|].
    cbn [cells_bytes cbytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes]. rewrite app_nil_r, length_map. lia. }
  split; [| split; [| split]].
  - intros off w i Hin Hi.
    destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; injection E as <- <-.
    + exact (FLD (G + 0) _ (fun m' T' => proj1 (GET m' T')) ltac:(left; cbn [cbytes]; apply length_le4) 4 i ltac:(cbn [cbytes]; rewrite length_le4; reflexivity) Hi).
    + exact (FLD (G + 8) _ (fun m' T' => proj1 (proj2 (GET m' T'))) ltac:(right; cbn [cbytes]; apply length_le8) 8 i ltac:(cbn [cbytes]; rewrite length_le8; reflexivity) Hi).
    + exact (FLD (G + 20) _ (fun m' T' => proj1 (proj2 (proj2 (GET m' T')))) ltac:(left; cbn [cbytes]; apply length_le4) 4 i ltac:(cbn [cbytes]; rewrite length_le4; reflexivity) Hi).
    + exact (FLD (G + 24) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (GET m' T'))))) ltac:(right; cbn [cbytes]; apply length_le8) 8 i ltac:(cbn [cbytes]; rewrite length_le8; reflexivity) Hi).
    + exact (FLD (G + 32) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (GET m' T')))))) ltac:(left; cbn [cbytes]; apply length_le4) 4 i ltac:(cbn [cbytes]; rewrite length_le4; reflexivity) Hi).
    + exact (FLD (G + 40) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T'))))))) ltac:(right; cbn [cbytes]; apply length_le8) 8 i ltac:(cbn [cbytes]; rewrite length_le8; reflexivity) Hi).
    + exact (FLD (G + 56) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T')))))))) ltac:(right; cbn [cbytes]; apply length_le8) 8 i ltac:(cbn [cbytes]; rewrite length_le8; reflexivity) Hi).
    + exact (FLD (G + 68) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T'))))))))) ltac:(left; cbn [cbytes]; apply length_le4) 4 i ltac:(cbn [cbytes]; rewrite length_le4; reflexivity) Hi).
  - intros l p El Hp i Hi.
    assert (Ep : p = dd_ptr HA (hkey id 1) (gzh_extra g)) by (unfold dd_ptr; rewrite El, Hp; reflexivity).
    subst p. exact (BUF _ _ l (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T')))))))))) El i Hi).
  - intros l p El Hp i Hi.
    assert (Ep : p = dd_ptr HA (hkey id 2) (gzh_name g)) by (unfold dd_ptr; rewrite El, Hp; reflexivity).
    subst p. exact (BUF _ _ l (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T'))))))))))) El i Hi).
  - intros l p El Hp i Hi.
    assert (Ep : p = dd_ptr HA (hkey id 3) (gzh_comment g)) by (unfold dd_ptr; rewrite El, Hp; reflexivity).
    subst p. exact (BUF _ _ l (fun m' T' => proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T'))))))))))) El i Hi).
Qed.

(** a byte outside r12b's regions is outside every region deflate writes (so gzx_frame_out's bytes give W1's
    gzx_apart, over the cells it reads) *)
Lemma gzx_out_of_outside : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv a,
  ZdRepU.srep_at m L HA pv z ds S p gh -> lo + 528 <= bv_unsigned sp ->
  outside (ZdStmt2DU.strm_ivls L pv ds ++ [(outp - 1, outp + cap); (lo, bv_unsigned sp)]) a ->
  ~ MemRel.in_franges (Defl6x_1.gzx_regions S p (ZdDeflRepU.zp_of inp outp resv)
                         (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp)) a.
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv a SA SPL O.
  apply ZdDeflRepU.outside_app_inv in O as [O1 (O2 & O3 & _)].
  unfold ZdStmt2DU.strm_ivls in O1. destruct O1 as [OV OB].
  apply (gzx_out_regions m L HA pv z ds S p gh inb inp outp cap lo sp resv a SA SPL O3).
  - intros FV. apply OV. unfold LibRepP.fp_strm in FV. unfold ZdStmtDU.ZSTRM_SIZE. cbn in FV |- *. lia.
  - exact (ZdDeflRepU.outside_fp_blks L _ a OB).
  - exact O2.
Qed.

(** ** W3's form (       's Defl6xApi.gzx_apart6u, deflate_run6ug's premise): the same regions with deflate()'s own
    64-byte frame and the whole state block (ds6u_SIZE) *)
Lemma gzx_out_regions6u : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv a,
  ZdRepU.srep_at m L HA pv z ds S p gh -> lo + 528 <= bv_unsigned sp ->
  ~ (lo <= a < bv_unsigned sp) -> ~ LibRepP.fp_strm pv a -> ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a ->
  ~ (outp - 1 <= a < outp + cap) ->
  ~ MemRel.in_franges (Defl6xApi.gzx_regions6u S p (ZdDeflRepU.zp_of inp outp resv)
                         (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp)) a.
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv a SA SPL HA0 NV NB NO.
  destruct SA as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI).
  destruct DZ as (WB & HB & EWS & EWM & EHS & EHM & EHSH & ELB & EWIN & LW & LP & LH & LB & EPBS).
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  rewrite LW in GW. rewrite LP in GP. rewrite LH in GH. rewrite LB in GB.
  replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in GB by lia.
  unfold DS6u.ds6u_SIZE in GS.
  rewrite (ZdDeflRepU.def_blks_in ds bw bp bh bb EBW EBP EBH EBB) in NB.
  set (ids := [ds_self_blk ds; bw; bp; bh; bb]) in *.
  destruct (ZdDeflRepU.grant_in_blk L ids (ds_self_blk ds) S 5968 (in_eq _ _) GS) as (_ & _ & _ & _ & _ & FS).
  destruct (ZdDeflRepU.grant_in_blk L ids bw (DSLayout.p_window p) (2 * ds_w_size ds) (in_cons _ _ _ (in_eq _ _)) GW)
    as (_ & _ & _ & _ & _ & FW).
  destruct (ZdDeflRepU.grant_in_blk L ids bp (DSLayout.p_prev p) (2 * ds_w_size ds)
              (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))) GP) as (_ & _ & _ & _ & _ & FP).
  destruct (ZdDeflRepU.grant_in_blk L ids bh (DSLayout.p_head p) (2 * ds_hash_size ds)
              (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))) GH) as (_ & _ & _ & _ & _ & FH).
  destruct (ZdDeflRepU.grant_in_blk L ids bb (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4)
              (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))) GB) as (_ & _ & _ & _ & _ & FB).
  unfold Defl6xApi.gzx_regions6u, Defl6uApi.DEFL_K6u, DS6u.ds6u_SIZE, zsl_SIZE, ZdDeflRepU.zp_of.
  cbn [MemRel.in_franges zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call
       cs_out_rev cs_avail_out zc_avail_out length Z.of_nat Z.add].
  intros [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]].
  - lia.
  - exact (NB (FS a ltac:(lia))).
  - exact (NB (FW a H)).
  - exact (NB (FP a H)).
  - exact (NB (FH a H)).
  - exact (NB (FB a H)).
  - apply NV. unfold LibRepP.fp_strm. rewrite <- PS. cbn. lia.
  - apply NO. lia.
Qed.

(** W3's gzx_apart6u for the record of header id [id] at G, given r12b's premises at the call *)
Theorem gzx_apart6u_of : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv t id G E N C,
  ZdRepU.srep_at m L HA pv z ds S p gh -> lo + 528 <= bv_unsigned sp -> ATOP <= lo ->
  0 < id -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l) ->
  (forall l, gzh_name g = Some l -> In 0 l) -> (forall l, gzh_comment g = Some l -> In 0 l) ->
  obuf_ptr HA (hkey id 1) (gzh_extra g) E -> obuf_ptr HA (hkey id 2) (gzh_name g) N ->
  obuf_ptr HA (hkey id 3) (gzh_comment g) C ->
  gzrec_below t HA id ATOP ->
  (forall a, gzrec_fp t HA id a ->
     ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a /\ ~ (outp - 1 <= a < outp + cap)) ->
  Defl6xApi.gzx_apart6u S p (ZdDeflRepU.zp_of inp outp resv)
    (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp) G E N C g.
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv t id G E N C SA SPL ATL Pid HG g XL NN NC PE PN PC
    (BS & BE & BN & BC) AP.
  assert (OUT : forall a, gzrec_fp t HA id a -> a < ATOP ->
     ~ MemRel.in_franges (Defl6xApi.gzx_regions6u S p (ZdDeflRepU.zp_of inp outp resv)
                            (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp)) a).
  { intros a F Ha. destruct (AP a F) as (A1 & A2 & A3). exact (gzx_out_regions6u m L HA pv z ds S p gh inb inp outp cap
      lo sp resv a SA SPL ltac:(lia) A1 A2 A3). }
  pose proof (BS G HG) as B80. change (Z.of_N SIZEOF_gz_header) with 80 in B80.
  unfold Defl6xApi.gzx_apart6u. split; [| split; [| split]].
  - apply Defl6x_1.rcells_of80.
    intros x Hx. apply OUT; [| lia]. split; [exact Pid|]. exists G. split; [exact HG|]. cbv zeta. left.
    change (Z.of_N SIZEOF_gz_header) with 80. exact Hx.
  - intros EN x Hx. revert PE. destruct (gzh_extra g) as [l|] eqn:Ex; intros PE; cbn [obuf_ptr] in PE;
      [| exfalso; exact (EN PE)].
    pose proof (XL l eq_refl) as Xl. pose proof (BE l E Ex PE) as Bt. unfold zlength in Xl.
    apply OUT; [| lia]. split; [exact Pid|]. exists G. split; [exact HG|]. cbv zeta. right; left.
    exists l, E. split; [exact Ex|]. split; [exact PE| lia].
  - intros l En x Hx. rewrite En in PN. cbn [obuf_ptr] in PN.
    pose proof (dd_nul_lt l (NN l En)) as Nl. pose proof (BN l N En PN) as Bt.
    apply OUT; [| lia]. split; [exact Pid|]. exists G. split; [exact HG|]. cbv zeta. right; right; left.
    exists l, N. split; [exact En|]. split; [exact PN| lia].
  - intros l Ec x Hx. rewrite Ec in PC. cbn [obuf_ptr] in PC.
    pose proof (dd_nul_lt l (NC l Ec)) as Nl. pose proof (BC l C Ec PC) as Bt.
    apply OUT; [| lia]. split; [exact Pid|]. exists G. split; [exact HG|]. cbv zeta. right; right; right.
    exists l, C. split; [exact Ec|]. split; [exact PC| lia].
Qed.

(** a byte outside r12b's regions is outside every region deflate writes, W3's form *)
Lemma gzx_out_of_outside6u : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv a,
  ZdRepU.srep_at m L HA pv z ds S p gh -> lo + 528 <= bv_unsigned sp ->
  outside (ZdStmt2DU.strm_ivls L pv ds ++ [(outp - 1, outp + cap); (lo, bv_unsigned sp)]) a ->
  ~ MemRel.in_franges (Defl6xApi.gzx_regions6u S p (ZdDeflRepU.zp_of inp outp resv)
                         (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp)) a.
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv a SA SPL O.
  apply ZdDeflRepU.outside_app_inv in O as [O1 (O2 & O3 & _)].
  unfold ZdStmt2DU.strm_ivls in O1. destruct O1 as [OV OB].
  apply (gzx_out_regions6u m L HA pv z ds S p gh inb inp outp cap lo sp resv a SA SPL O3).
  - intros FV. apply OV. unfold LibRepP.fp_strm in FV. unfold ZdStmtDU.ZSTRM_SIZE. cbn in FV |- *. lia.
  - exact (ZdDeflRepU.outside_fp_blks L _ a OB).
  - exact O2.
Qed.

(** W3's gzx_apart6u at the record of header id [id] at G, from r12b's frame premise at the concrete trep (the
    one-byte-change argument, gzx_frame_out): the 8 read cells and the 3 buffers lie outside r12b's regions *)
Theorem gzx_apart6u_frame : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv
    t LA id G E N C,
  ZdRepU.srep_at m L HA pv z ds S p gh -> lo + 528 <= bv_unsigned sp ->
  trep m t LA HA ->
  (forall m' : mem, munch (ZdStmt2DU.strm_ivls L pv ds ++ [(outp - 1, outp + cap); (lo, bv_unsigned sp)]) m m' ->
     trep m' t LA HA) ->
  0 < id -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l) ->
  (forall l, gzh_name g = Some l -> In 0 l) -> (forall l, gzh_comment g = Some l -> In 0 l) ->
  obuf_ptr HA (hkey id 1) (gzh_extra g) E -> obuf_ptr HA (hkey id 2) (gzh_name g) N ->
  obuf_ptr HA (hkey id 3) (gzh_comment g) C ->
  Defl6xApi.gzx_apart6u S p (ZdDeflRepU.zp_of inp outp resv)
    (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp) G E N C g.
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv t LA id G E N C SA SPL TR HF Pid HG g XL NN NC PE PN PC.
  destruct (gzx_frame_out m t LA HA _ id G TR HF Pid HG) as (FC & FE & FN & FCm). fold g in FE, FN, FCm.
  assert (OUT : forall a, outside (ZdStmt2DU.strm_ivls L pv ds ++ [(outp - 1, outp + cap); (lo, bv_unsigned sp)]) a ->
     ~ MemRel.in_franges (Defl6xApi.gzx_regions6u S p (ZdDeflRepU.zp_of inp outp resv)
                            (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp)) a)
    by (intros a O; exact (gzx_out_of_outside6u m L HA pv z ds S p gh inb inp outp cap lo sp resv a SA SPL O)).
  unfold Defl6xApi.gzx_apart6u. split; [| split; [| split]].
  - intros o w Hin x Hx. apply OUT. replace x with (G + o + (x - G - o)) by lia.
    apply (FC o w (x - G - o) Hin). lia.
  - intros EN x Hx. revert PE. destruct (gzh_extra g) as [l|] eqn:Ex; intros PE; cbn [obuf_ptr] in PE;
      [| exfalso; exact (EN PE)].
    pose proof (XL l eq_refl) as Xl. unfold zlength in Xl.
    apply OUT. replace x with (E + (x - E)) by lia.
    (* destruct ... eqn also rewrote FE's premise to Some l = Some l *)
    first [ apply (FE l E Ex PE) | apply (FE l E eq_refl PE) ]. lia.
  - intros l En x Hx. rewrite En in PN. cbn [obuf_ptr] in PN.
    pose proof (dd_nul_lt l (NN l En)) as Nl.
    apply OUT. replace x with (N + (x - N)) by lia. apply (FN l N En PN). lia.
  - intros l Ec x Hx. rewrite Ec in PC. cbn [obuf_ptr] in PC.
    pose proof (dd_nul_lt l (NC l Ec)) as Nl.
    apply OUT. replace x with (C + (x - C)) by lia. apply (FCm l C Ec PC). lia.
Qed.

End Apart.

(* The firewall (the CkELia / Crc6u pattern, as ZdHdrpApiU): this file's Require closure sets zify's division flag to
   false (D6U's Defl6x_1 and its kit); M5's statement-side importers saw true before. Put it back for them. *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
