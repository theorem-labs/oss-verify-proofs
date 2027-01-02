(*            (shared C5               , rules                ):                                 ,                 11-15 text                                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*          (               ),           ,             helper (                                  ; owner          ;
                          row Zd/ZdDeflW4 + star, the 7 W4 texts): the WRITER of this AU text. Both route, bundle
                            
   (          b06fdb61): port_r4 +             of the       11-15 Both source f1ee680ec4a2c951a513089d04832b02 (guard 0), retarget_r5
   +              SPEED edition carried from the placed ASan r2 twin                                                                  (3-way merge over the
           template                                 , my copies of          's p1carry tools): nothing to carry (relabel only).
   Closed arity: no Section, no pin. Numeral decisions (decscan r17 0 after the carry): none.
   Statements: the Both port's (paths / names / AddrAU forms only). *)
(* BOTH-image text Both/DUA/Zd/ZdDeflW4PostA.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (W4, ASan deflate() at the stream, the call-level half of the POST,           ): the ASan twin of
   DU/Zd/ZdDeflPostU (E7.4) over the run's pointer record ZdDeflW4A.zp_ofB: from the run's stream (ZR6a's zsl_scalars /
   zsl_outA6a) and the model's call-level facts (RefDeflatePost.zpost_ok), deflate_hkA's cursors, output buffer,
   consumed / output bounds, output bytes and return-code range; and srep_defA_at_hz of the run's result (the twin's
   gzhead id put back), its model facts and the result's zero shadow as premises. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate RefDeflatePost DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD ZtSizeKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** *** the cursors after the run: ZR6a's stream fields back as dsl.c's cursor cells *)
Lemma cursors_afterA : forall (m m' : mem) pv inp n outp cap S resv za zf cur ma st,
  ZdDeflRepA.zs_cursorsA m pv inp n outp cap -> wmono psegs m m' ->
  zsl_scalars Segs6a.s6a_segs m' pv (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) S st ->
  ZdDeflRepA.zs_cursorsA m' pv (inp + cs_next_in st) (cs_avail_in st)
                         (outp + Z.of_nat (length (cs_out_rev st))) (cs_avail_out st).
Proof.
  intros m m' pv inp n outp cap S resv za zf cur ma st (C1 & C2 & C3 & C4) WM ZS.
  pose proof (zsl_next_in _ m' pv _ S st ZS) as F1. pose proof (zsl_avail_in _ m' pv _ S st ZS) as F2.
  pose proof (zsl_next_out _ m' pv _ S st ZS) as F3. pose proof (zsl_avail_out _ m' pv _ S st ZS) as F4.
  unfold ZdDeflW4A.zp_ofB in F1, F3. cbn [zp_in zp_out] in F1, F3.
  split; [exact (ZdDeflRepA.rw8_of_cellA m m' _ _ _ C1 WM F1)|].
  split; [exact (ZdDeflRepA.rw4_of_cellA m m' _ _ _ C2 WM F2)|].
  split; [exact (ZdDeflRepA.rw8_of_cellA m m' _ _ _ C3 WM F3)| exact (ZdDeflRepA.rw4_of_cellA m m' _ _ _ C4 WM F4)].
Qed.

(** one-byte cells of a list of values are the bytes of the list *)
Lemma bytes_at_of_cells1A : forall (m : mem) a (l : list Z), 0 <= a -> a + zlength l <= 2^64 ->
  MemRel.cells Segs6a.s6a_segs m a 1 1 (zlength l) (fun i => nth (Z.to_nat i) l 0) ->
  bytes_at psegs m a (Stdio.to_bytes l).
Proof.
  intros m a l Ha Hl H. unfold zlength in Hl. split; [exact Ha|].
  split; [unfold Stdio.to_bytes; rewrite length_map; exact Hl|].
  intros i Hi. unfold Stdio.to_bytes in *. rewrite length_map in Hi.
  specialize (H (Z.of_nat i) ltac:(unfold zlength; lia)). cbv beta in H. rewrite Nat2Z.id in H.
  apply CellBridge.cell_ov in H. unfold Segs6a.s6a_segs in H.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.ov_rdn, rdn_unfold in H.
  replace (Z_to_bv 64 (a + 1 * Z.of_nat i)) with (wa (a + Z.of_nat i)) in H by (unfold wa; f_equal; lia).
  rewrite nth_error_map, (nth_error_nth' l 0) by lia. cbn [option_map].
  destruct (mrd psegs m (wa (a + Z.of_nat i))) as [b|]; [| discriminate H].
  cbn in H. injection H as E. rewrite E. reflexivity.
Qed.

(** mapped memory holds some bytes *)
Lemma bytes_at_mappedA : forall (n : nat) (m : mem) a, 0 <= a -> a + Z.of_nat n <= 2^64 -> MemRel.mapped m a (Z.of_nat n) ->
  exists bs, length bs = n /\ bytes_at psegs m a bs.
Proof.
  induction n as [|n IH]; intros m a Ha Hn Hm.
  - exists []. split; [reflexivity|]. split; [exact Ha|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - destruct (m (wa a)) as [b|] eqn:Eb.
    2:{ exfalso. apply (Hm (wa a)); [rewrite wa_unsigned by lia; lia | exact Eb]. }
    destruct (IH m (a + 1) ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply Hm; lia)) as (bs & L & (_ & _ & B)).
    exists (b :: bs). split; [cbn; rewrite L; reflexivity|].
    split; [exact Ha|]. split; [cbn [length]; lia|].
    intros [|i] Hi.
    + cbn [nth_error]. rewrite Z.add_0_r. unfold mrd. rewrite Eb. reflexivity.
    + cbn [nth_error]. cbn [length] in Hi. rewrite <- (B i) by lia. f_equal. f_equal. lia.
Qed.

(** the output buffer after the run: the stream's output bytes, then the rest of the room *)
Lemma out_afterA : forall (m m' : mem) outp cap junk inp resv za zf cur ma st,
  rw_cells psegs m outp [CB (Z.to_nat cap) junk] -> wmono psegs m m' -> 0 <= cap ->
  (outp + cap <= AddrAU.img_lo \/ AddrAU.img_hi <= outp) ->
  DeflBlkApi6a.zsl_outA6a m' (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) st ->
  Z.of_nat (length (cs_out_rev st)) <= cap ->
  exists junk', rw_cells psegs m' outp [CB (length (cs_output st)) (Stdio.to_bytes (cs_output st));
                                        CB (Z.to_nat (cap - zlength (cs_output st))) junk'].
Proof.
  intros m m' outp cap junk inp resv za zf cur ma st [_ W] WM C0 OI OA NO.
  cbn [cells_size csize] in W. rewrite Nat.add_0_r, Z2Nat.id in W by lia.
  pose proof (wr_at_transport psegs m m' outp cap W WM) as W'.
  pose proof (ZdDeflRepA.mapped_of_wr_atA m' outp cap W' OI) as MP.
  pose proof W' as (Wa & Wb & _).
  pose proof (RefDeflatePost.zlength_cs_output st) as LO. unfold zlength at 2 in LO.
  set (out := cs_output st) in *.
  assert (BO : bytes_at psegs m' outp (Stdio.to_bytes out)).
  { apply bytes_at_of_cells1A; [exact Wa| clear - LO NO Wb; lia|].
    unfold DeflBlkApi6a.zsl_outA6a in OA. unfold ZdDeflW4A.zp_ofB in OA. cbn [zp_out] in OA. rewrite LO. exact OA. }
  destruct (bytes_at_mappedA (Z.to_nat (cap - zlength out)) m' (outp + zlength out))
    as (bs & L & BJ).
  { pose proof (zlength_nonneg out). clear - LO NO Wa. lia. }
  { rewrite Z2Nat.id by (clear - LO NO; lia). clear - Wb. lia. }
  { rewrite Z2Nat.id by (clear - LO NO; lia). apply (MemRel.mapped_sub m' outp cap); [exact MP| | ]; clear - LO NO Wa; lia. }
  exists bs. split.
  - split; [cbn [cells_wf cell_wf]; split; [unfold Stdio.to_bytes; apply length_map| split; [exact L| exact I]]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. apply bytes_at_app. split; [exact BO|].
    unfold Stdio.to_bytes. rewrite length_map. fold (zlength out). exact BJ.
  - cbn [cells_size csize]. rewrite Nat.add_0_r.
    replace (Z.of_nat (length out + Z.to_nat (cap - zlength out))) with cap by (unfold zlength in *; clear - LO NO; lia).
    exact W'.
Qed.

(** the cursors, the output buffer and the bounds of deflate_hkA's POST, for the call [mkZCall inb cap z] whose run
    left the stream [st] with code [rc] *)
Lemma post_ioA : forall (m m' : mem) pv inp (inb : list Z) outp cap (junk : list byte) S resv za zf cur ma z st rc,
  ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp cap -> wmono psegs m m' ->
  rw_cells psegs m outp [CB (Z.to_nat cap) junk] -> 0 <= cap ->
  (outp + cap <= AddrAU.img_lo \/ AddrAU.img_hi <= outp) ->
  zsl_scalars Segs6a.s6a_segs m' pv (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) S st ->
  DeflBlkApi6a.zsl_outA6a m' (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) st ->
  RefDeflatePost.zpost_ok (mkZCall inb cap z) st rc ->
  ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed (zret_of_cs st rc)) (zlength inb - zr_consumed (zret_of_cs st rc))
                         (outp + zlength (zr_output (zret_of_cs st rc))) (cap - zlength (zr_output (zret_of_cs st rc)))
  /\ (exists junk', rw_cells psegs m' outp
                      [CB (length (zr_output (zret_of_cs st rc))) (Stdio.to_bytes (zr_output (zret_of_cs st rc)));
                       CB (Z.to_nat (cap - zlength (zr_output (zret_of_cs st rc)))) junk'])
  /\ 0 <= zr_consumed (zret_of_cs st rc) <= zlength inb /\ zlength (zr_output (zret_of_cs st rc)) <= cap
  /\ Forall (fun b => 0 <= b < 256) (zr_output (zret_of_cs st rc))
  /\ -2^31 <= zr_rc (zret_of_cs st rc) < 2^31.
Proof.
  intros m m' pv inp inb outp cap junk S resv za zf cur ma z st rc CUR WM OUT C0 OI ZS OA ZP.
  destruct ZP as ((NI0 & AI0 & EIN) & (AO0 & EOUT) & _ & _ & BY & RC).
  cbn [zc_input zc_avail_out] in EIN, EOUT.
  pose proof (RefDeflatePost.zlength_cs_output st) as LO.
  assert (NO : Z.of_nat (length (cs_out_rev st)) <= cap) by (unfold zlength in EOUT; lia).
  cbn [zret_of_cs zr_consumed zr_output zr_rc].
  pose proof (cursors_afterA m m' pv inp (zlength inb) outp cap S resv za zf cur ma st CUR WM ZS) as C'.
  replace (cs_avail_in st) with (zlength inb - cs_next_in st) in C' by lia.
  replace (cs_avail_out st) with (cap - zlength (cs_output st)) in C' by (unfold zlength in *; lia).
  replace (Z.of_nat (length (cs_out_rev st))) with (zlength (cs_output st)) in C' by (unfold zlength in *; lia).
  split; [exact C'|].
  split; [exact (out_afterA m m' outp cap junk inp resv za zf cur ma st OUT WM C0 OI OA NO)|].
  split; [lia|].
  split; [unfold zlength in *; lia|].
  split; [rewrite RefDeflatePost.cs_output_rev; apply Forall_rev; exact BY| exact RC].
Qed.

(** *** the twin's representation after the run *)

(** srep_defA_at of the run's result [X] with the twin's gzhead id put back: block ids and gzhead kept by the model
    (DeflInvBk.dkeep_deflate_core, ZtKeepD.gzk_deflate_core), array lengths by lzk, sizes by ZtSizeKeepD; the result's
    message word one of zmsg_defA's, its stream scalars' ranges, its three model facts and its zero shadow are
    premises *)
Lemma srep_at_runA : forall za zf hdr (m m' : mem) L HA pv z ds S p gh (inb : list Z) cap flush inp outp resv cur ma,
  let X := fst (Deflate.deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush) in
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> wmono psegs m m' ->
  DeflBlkApi6a.ZR6a m' S p (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) X ->
  DeflBlkApi6_free.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) X ->
  ZdRepA.zmsg_defA (cs_msg (ds_strm X)) (ZdDeflW4A.zmsg_mapA cur ma (cs_msg (ds_strm X))) ->
  0 <= cs_total_in (ds_strm X) < 2^64 -> 0 <= cs_total_out (ds_strm X) < 2^64 -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  -2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ZdRepA.dsk_rangesA X -> ZdRepA.dsk_bytesA X -> ZdDeflRepA.dinv_mA X -> ZdRepA.dsk_shA m' X S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zstrm_of_cs (ds_strm X)) (set_gzhead X (ds_gzhead ds)) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh inb cap flush inp outp resv cur ma X SA WM ZR LZ EMA TIR TOR ADR DTR
         RG BY IM SH.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _ & _ & _ & _ & _ & _ & _ & _ & IV0 & _).
  destruct ZR as (SC & AR & TL & WA & PA & HDA & PBA & ZL & _ & _). rewrite PS in ZL.
  apply ZdDeflW4A.zsl_scalars_BA in ZL.
  pose proof (DeflInvBk.dkeep_deflate_core (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)) flush) as DK.
  fold X in DK. destruct DK as (ESB & EWB & EPB & EHB & EBB & _).
  cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_gzhead] in ESB, EWB, EPB, EHB, EBB.
  assert (GX : ds_gzhead X = gh).
  { pose proof (ZtKeepD.gzk_deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush) as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. reflexivity. }
  destruct LZ as (LW0 & LH0 & LL0 & LW & LP & LH & LB & _).
  cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in LW0, LH0, LL0, LW, LP, LH, LB.
  pose proof SZ0 as SZ1.
  destruct SZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & AW & AP & AH & AB & _).
  destruct (ZtSizeKeepD.szk_deflate_core_fields (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  assert (SZ : ZdRepA.dsizesA X)
    by exact (ZdDeflRepA.dsizesA_after ds X SZ1 E1 E2 E3 E4 E5 E6 E7 LW0 LH0 LL0 LW LP LH LB).
  assert (IV : ZdRepA.dsk_invA X S p)
    by (apply (ZdDeflRepA.dsk_invA_after ds X S p IV0 IM); clear - LW LP LH LB AW AP AH AB; lia).
  apply (ZdDeflRepA.srep_defA_at_afterA za zf hdr m m' L HA pv z ds S p gh _ X SA WM
           (ZdDeflRepA.zsrep_afterA ZdRepA.zmsg_defA za zf m m' pv S z inp outp resv _ (ds_strm X) ZS WM ZL EMA
              TIR TOR ADR DTR) GX
           SC AR TL WA PA HDA PBA ESB EWB EPB EHB EBB); try lia.
  all: assumption.
Qed.
