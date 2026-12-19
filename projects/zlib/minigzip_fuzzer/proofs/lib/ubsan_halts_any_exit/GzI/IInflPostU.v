(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of IInflPostP.v (md5 e7df524d), made by
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, gzio): inflate's post at gzio's plain instance, model and memory only:
   the twin model steps (model_R / model_W / model_D) and the posts of the three exits (postR: no window asked;
   postW: the window granted, over the regions the walk writes; postD: the window denied, IRealS.inflate_den,
   over D1-D6, inflate_den's post facts). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzContractsRs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inflate HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateInvCall InflateInvC InflateInvW InflateCall InflateIeq
  InflateIeqApi InflateIeqHarness InflateSmodR InflatePostR InflateResultR InflateWinLenR InflateDtOblivP InfcCall
  InflateCarDef.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ExSmallIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IInstRU IRealS IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealP IRealSCong.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealSWb IRealSL.   (* 1.4 (as the plain IInflPostP): wbits stays 15 *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require Import InflPreU InflPostU InflMsgU TwinC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require InflPostWU InflPostR2U.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateWinLenSR.
(* the plain twin's closure Requires Spec/MallocCtrl, whose `Global Set Keyed Unification` (its line 168) is on in the
   plain proofs (`rewrite EX0' in PO` under a `set` local needs it); this file's closure does not, so set it here, Local *)
Local Set Keyed Unification.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** an oracle that grants nothing: the model's [None] answer *)
Definition hfail : horacle := mkHO (fun _ => true) (fun _ _ => 0) (fun _ => iz0).

Lemma rcs_of_IRCS : forall rc, In rc InflateCall.IRCS -> in_int rc /\ MgU.GzR.GzReadCallsG.inflate_rcs rc.
Proof.
  intros rc H. unfold InflateCall.IRCS in H. cbn [In] in H.
  unfold in_int, MgU.GzR.GzReadCallsG.inflate_rcs, GzDefs.Z_OK, GzDefs.Z_STREAM_END, GzDefs.Z_NEED_DICT, GzDefs.Z_BUF_ERROR,
    GzDefs.Z_STREAM_ERROR, GzDefs.Z_DATA_ERROR, GzDefs.Z_MEM_ERROR.
  cbv in H.
  lia.
Qed.

(** the data-type-erased result's fields *)
Lemma zrdt_fields : forall a b, InflateDtOblivP.zrdt a = InflateDtOblivP.zrdt b ->
  zr_consumed a = zr_consumed b /\ zr_output a = zr_output b /\ zr_rc a = zr_rc b
  /\ zs_total_in (zr_strm a) = zs_total_in (zr_strm b) /\ zs_total_out (zr_strm a) = zs_total_out (zr_strm b)
  /\ zs_adler (zr_strm a) = zs_adler (zr_strm b) /\ zs_msg (zr_strm a) = zs_msg (zr_strm b).
Proof.
  intros [ca oa [a1 a2 a3 a4 a5] ra] [cb ob [b1 b2 b3 b4 b5] rb] E.
  unfold InflateDtOblivP.zrdt, InflateDtOblivP.zsdt0 in E. cbn in E. injection E. intros. subst. cbn.
  repeat split.
Qed.

(** the model step at the twin: gzio's call (any data_type) against the walk's (data_type [d]) *)
Lemma model_R : forall x t zc d s0 zr0 ask0 t' zr2 ask2,
  InflateInvCall.UI x -> InflateInvW.WCL x -> InflateIeq.SEQ x t ->
  InflateInvCall.zcall_ok (InflateIeqApi.zc_dt zc d) ->
  inflate_p ivar_ref None x zc Z_NO_FLUSH = ((s0, zr0), ask0) ->
  inflate_p ivar_ref None t (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH = ((t', zr2), ask2) ->
  exists zr0', inflate_p ivar_ref None x (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH = ((s0, zr0'), ask0)
    /\ InflateDtOblivP.zrdt zr0' = InflateDtOblivP.zrdt zr0
    /\ ask2 = ask0 /\ InflateIeq.SEQ s0 t' /\ InflateIeqApi.zret_dteq zr0' zr2.
Proof.
  intros x t zc d s0 zr0 ask0 t' zr2 ask2 U W SQ ZC E0 E2.
  pose proof (InflateDtOblivP.inflate_p_dt d ivar_ref None x zc Z_NO_FLUSH) as (D1 & D2 & D3). cbv zeta in D1, D2, D3.
  change (InflateDtOblivP.zcdt d zc) with (InflateIeqApi.zc_dt zc d) in D1, D2, D3.
  rewrite E0 in D1, D2, D3. cbn [fst snd] in D1, D2, D3.
  destruct (inflate_p ivar_ref None x (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH) as [[s0x zr0'] ask0x] eqn:E0'.
  cbn [fst snd] in D1, D2, D3. subst s0x ask0x.
  pose proof (InflateIeqHarness.inflate_p_cong hfail hfail 0 x t (InflateIeqApi.zc_dt zc d) d Z_NO_FLUSH
                (fun _ => eq_refl) U ZC W SQ) as (C1 & C2).
  change (hans hfail 0) with (@None (Prog.blk * (Z -> Z))) in C1, C2.
  change (InflateIeqApi.zc_dt (InflateIeqApi.zc_dt zc d) d) with (InflateIeqApi.zc_dt zc d) in C1, C2.
  rewrite E0', E2 in C1, C2. cbn [fst snd] in C1, C2. destruct C2 as (ZD & SQ').
  exists zr0'. split; [reflexivity|]. split; [exact D2|]. split; [exact C1|]. split; [exact SQ'| exact ZD].
Qed.

(** an oracle that grants block 6 (IB_WINDOW) with bytes [g] *)
Definition hgive (g : Z -> Z) : horacle := mkHO (fun _ => false) (fun _ => g) (fun _ => iz0).

(** the granted window: gzio's model call (answer [g1]) against the twin's walk (answer [g2]) *)
Lemma model_W : forall x t zc d (g1 g2 : Z -> Z) s0 zr0 ask0 t' zr2 ask2,
  InflateInvCall.UI x -> InflateInvW.WCL x -> InflateIeq.SEQ x t ->
  InflateInvCall.zcall_ok (InflateIeqApi.zc_dt zc d) ->
  inflate_p ivar_ref (Some (IB_WINDOW, g1)) x zc Z_NO_FLUSH = ((s0, zr0), ask0) ->
  inflate_p ivar_ref (Some (IB_WINDOW, g2)) t (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH = ((t', zr2), ask2) ->
  exists zr0', inflate_p ivar_ref (Some (IB_WINDOW, g1)) x (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH = ((s0, zr0'), ask0)
    /\ InflateDtOblivP.zrdt zr0' = InflateDtOblivP.zrdt zr0
    /\ ask2 = ask0 /\ InflateIeq.SEQ s0 t' /\ InflateIeqApi.zret_dteq zr0' zr2.
Proof.
  intros x t zc d g1 g2 s0 zr0 ask0 t' zr2 ask2 U W SQ ZC E0 E2.
  pose proof (InflateDtOblivP.inflate_p_dt d ivar_ref (Some (IB_WINDOW, g1)) x zc Z_NO_FLUSH) as (D1 & D2 & D3).
  cbv zeta in D1, D2, D3.
  change (InflateDtOblivP.zcdt d zc) with (InflateIeqApi.zc_dt zc d) in D1, D2, D3.
  rewrite E0 in D1, D2, D3. cbn [fst snd] in D1, D2, D3.
  destruct (inflate_p ivar_ref (Some (IB_WINDOW, g1)) x (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH) as [[s0x zr0'] ask0x] eqn:E0'.
  cbn [fst snd] in D1, D2, D3. subst s0x ask0x.
  pose proof (InflateIeqHarness.inflate_p_cong (hgive g1) (hgive g2) 6 x t (InflateIeqApi.zc_dt zc d) d Z_NO_FLUSH
                (fun _ => eq_refl) U ZC W SQ) as (C1 & C2).
  change (hans (hgive g1) 6) with (Some (IB_WINDOW, g1)) in C1, C2.
  change (hans (hgive g2) 6) with (Some (IB_WINDOW, g2)) in C1, C2.
  change (InflateIeqApi.zc_dt (InflateIeqApi.zc_dt zc d) d) with (InflateIeqApi.zc_dt zc d) in C1, C2.
  rewrite E0', E2 in C1, C2. cbn [fst snd] in C1, C2. destruct C2 as (ZD & SQ').
  exists zr0'. split; [reflexivity|]. split; [exact D2|]. split; [exact C1|]. split; [exact SQ'| exact ZD].
Qed.

Section PostR.
Context {ptr : Type}.
Variable addr : ptr -> Z.

Lemma postR : forall (m m' : mem) S ni no (i : istate ptr) (inb w : list Z) (jdt : list byte) (t : inflate_state) p1 p2 nout
    s0 zr0 ask0 t' zr2 ask2,
  inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH = ((s0, zr0), ask0) ->
  inflate_p ivar_ref None t (InflateIeqApi.zc_dt (izc i inb (zlen w)) (dt_of jdt)) Z_NO_FLUSH = ((t', zr2), ask2) ->
  smodS (ii_x i) -> InflateIeq.SEQ (ii_x i) t ->
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S (ii_z i) t (addr (ii_s i)) (win_addr_u addr i) ->
  InflateInvC.UIc t -> InflateInvW.WCL t ->
  (forall pw, ii_w i = Some pw -> addr pw <> 0) ->
  is_wbits (ii_x i) = 15 ->
  rw_cells DUImg.psegs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2) ->
  u8arr DUImg.psegs m no (gz_bytes w) ->
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 -> - 2 ^ 31 <= dt_of jdt < 2 ^ 31 ->
  grows m m' -> wmono DUImg.psegs m m' -> mem_inv DUImg.psegs m' ->
  (forall x, no + nout <= x < no + zlen w -> m' (wa x) = m (wa x)) ->
  nout = zlength (zr_output zr2) ->
  FlInf6u.FL_IREP m' (FlGen6u.IP S (addr (ii_s i)) (win_addr_u addr i)) t' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S (ni + zr_consumed zr2) (zlen inb - zr_consumed zr2) (no + nout) (zlen w - nout)
                    (zr_strm zr2) (addr (ii_s i)) AddrU.f_zcalloc AddrU.f_zcfree ->
  ExSmallIface.holds DUImg.psegs m' no (zr_output zr2) ->
  let '(i', used, outb, rc, msg) := ifin i (ii_w i) (s0, zr0) in
  rc = zr_rc zr2 /\ in_int rc /\ MgU.GzR.GzReadCallsG.inflate_rcs rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w
  /\ (exists p1' p2', rw_cells DUImg.psegs m' S (zs_head (ni + used) (zlen inb - used) (i_tin i') (no + zlen outb)
                                                  (zlen w - zlen outb) (i_tout i') p1' p2'))
  /\ u8arr DUImg.psegs m' no (gz_bytes (lput w 0 outb)) /\ Forall (fun c => 0 <= c < 256) outb
  /\ zriUI addr m' S i'
  /\ iblocks i' = iblocks i
  /\ match msg with
     | None => rw_cells DUImg.psegs m' (S + ZSTREAM_PUB) [C8 (wz 0)]
     | Some bs => exists P, rw_cells DUImg.psegs m' (S + ZSTREAM_PUB) [C8 (wz P)] /\ cstr DUImg.psegs m' P bs
                   /\ ro_bytes DUImg.psegs P (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
                   /\ exists sl, ro_bytes DUImg.psegs (P + zlen bs + 1) sl /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                 /\ P + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64
     end.
Proof.
  intros m m' S ni no i inb w jdt t p1 p2 nout s0 zr0 ask0 t' zr2 ask2 EX0 EX2 SM SQ SAt UT WT WN WB15 ZH WIN HW HN DTR G WM MI'
         UNT EN IR' ZS' HLD'.
  destruct SM as (UX & WX & BX & LXX).
  pose proof SAt as (ZP & H0 & W6 & NS & _ & _ & _ & _ & _ & RG & _ & _ & _).
  pose proof ZP as ((msgp & jdt0 & jrs & MO & _) & ZR). unfold zrngS in ZR. destruct ZR as (RA & RTI & RTO).
  set (zc := izc i inb (zlen w)) in *. set (d := dt_of jdt) in *. set (zc' := InflateIeqApi.zc_dt zc d) in *.
  assert (LNI : zlength (zc_input zc') = zlen inb).
  { unfold zc', zc, izc, InflateIeqApi.zc_dt, zlength, zlen. cbn [zc_input]. rewrite length_map. reflexivity. }
  assert (ZC2 : InflateInvCall.zcall_ok zc').
  { unfold InflateInvCall.zcall_ok. rewrite LNI.
    unfold zc', zc, izc, InflateIeqApi.zc_dt, InflateIeqApi.zs_with_dt.
    cbn [zc_input zc_avail_out zc_strm zs_total_in zs_total_out zs_adler zs_data_type].
    split; [apply Forall_map, Forall_forall; intros v _; apply Z.mod_pos_bound; clear; lia|].
    split; [clear - HN; unfold zlen in *; lia|].
    split; [clear - HW; lia|]. split; [exact RTI|]. split; [exact RTO|]. split; [exact RA| exact DTR]. }
  assert (N4 : zlength (zc_input zc') + 4 < 2 ^ 32) by (rewrite LNI; clear - HN; lia).
  destruct (model_R (ii_x i) t zc d s0 zr0 ask0 t' zr2 ask2 UX WX SQ ZC2 EX0 EX2) as (zr0' & EX0' & D2 & EA & SQ' & ZD).
  (* the fields: zr0 = zr0' = zr2 but for data_type *)
  destruct (zrdt_fields _ _ D2) as (Fc & Fo & Fr & Fti & Fto & Fad & Fms).
  destruct ZD as (Zr & Zc & Zo & Zti & Zto & Zad & Zms).
  assert (Ec : zr_consumed zr0 = zr_consumed zr2) by congruence.
  assert (Eo : zr_output zr0 = zr_output zr2) by congruence.
  assert (Er : zr_rc zr0 = zr_rc zr2) by congruence.
  assert (Eti : zs_total_in (zr_strm zr0) = zs_total_in (zr_strm zr2)) by congruence.
  assert (Eto : zs_total_out (zr_strm zr0) = zs_total_out (zr_strm zr2)) by congruence.
  assert (Ead : zs_adler (zr_strm zr0) = zs_adler (zr_strm zr2)) by congruence.
  assert (Ems : zs_msg (zr_strm zr0) = zs_msg (zr_strm zr2)) by congruence.
  (* the model's post at the call *)
  pose proof (InflateCall.inflate_p_post ivar_ref None (ii_x i) zc' Z_NO_FLUSH UX ZC2 WX) as PO.
  rewrite EX0' in PO. cbn [fst snd] in PO. destruct PO as (_ & ZOK & PCN & POUT & PRC & _ & _).
  unfold InflateInvCall.zret_ok in ZOK. destruct ZOK as (_ & ZTI & ZTO & ZAD & _).
  rewrite LNI in PCN. change (zc_avail_out zc') with (zlen w) in POUT.
  pose proof (InflateResultR.infl_result_ok_uic ivar_ref None t zc' Z_NO_FLUSH ltac:(rewrite (iset_head0 t H0); exact UT)
                WT ZC2 N4) as RES.
  cbv zeta in RES. rewrite EX2 in RES. cbn [fst snd] in RES. destruct RES as (_ & _ & _ & _ & _ & BYT & MSGR).
  pose proof (InflateWinLenR.inflate_p_wl_none ivar_ref (ii_x i) zc Z_NO_FLUSH) as WLX. rewrite EX0 in WLX. cbn [fst] in WLX.
  pose proof (InflateWinLenR.inflate_p_wl_none ivar_ref t zc' Z_NO_FLUSH) as WLT. rewrite EX2 in WLT. cbn [fst] in WLT.
  pose proof (InflatePostR.inflate_p_wn ivar_ref None t zc' Z_NO_FLUSH NS) as WNT. cbv zeta in WNT. rewrite EX2 in WNT.
  cbn [fst] in WNT. destruct WNT as (WNw & WNm).
  pose proof (InfcCall.postc ivar_ref None t zc' Z_NO_FLUSH UT ZC2 N4 WT) as UT'. rewrite EX2 in UT'. cbn [fst] in UT'.
  pose proof (InflateSmodR.smod_inflate_ref None (ii_x i) zc' Z_NO_FLUSH UX WX BX LXX ZC2 N4) as SM'.
  cbv zeta in SM'. rewrite EX0' in SM'. cbn [fst] in SM'.
  (* the z_stream cells at zr0 *)
  assert (IZ0 : FlGen6u.izs_cells FlInf6u.FL_MSGA m' S (ni + zr_consumed zr0) (zlen inb - zr_consumed zr0)
                  (no + zlen (zr_output zr0)) (zlen w - zlen (zr_output zr0)) (zr_strm zr0) (addr (ii_s i))
                  AddrU.f_zcalloc AddrU.f_zcfree).
  { rewrite Ec, Eo. replace (zlen (zr_output zr2)) with nout by (rewrite EN; reflexivity).
    exact (izs_cells_eq m' S _ _ _ _ (zr_strm zr2) (zr_strm zr0) _ _ _ Eti Eto Ems Ead ZS'). }
  assert (MR0 : zs_msg (zr_strm zr0) = MSG_NULL \/ 10 <= zs_msg (zr_strm zr0) <= 27).
  { rewrite Ems. destruct MSGR as [E|E]; [| right; exact E].
    rewrite E. unfold zc', InflateIeqApi.zc_dt, InflateIeqApi.zs_with_dt. cbn [zc_strm zs_msg].
    unfold zc, izc. cbn [zc_strm]. destruct MO as [(E1 & _)|(E1 & _)]; [left; exact E1| right; exact E1]. }
  assert (ZR0 : zrngS (zr_strm zr0)).
  { unfold zrngS. rewrite <- Fti, <- Fto, <- Fad. split; [exact ZAD|]. split; [exact ZTI| exact ZTO]. }
  pose proof (post_srep_at m m' S (ii_z i) (zr_strm zr0) t t' (addr (ii_s i)) (win_addr_u addr i) _ _ _ _ SAt G WM IR' IZ0 MR0 ZR0
                UT' ltac:(rewrite WNw; exact W6) WNm WLT) as SAt'.
  (* the result *)
  unfold ifin. cbv beta iota zeta.
  rewrite Er.
  destruct (rcs_of_IRCS (zr_rc zr0') PRC) as (RI & RR). rewrite <- Zr in RI, RR.
  split; [reflexivity|]. split; [exact RI|]. split; [exact RR|].
  split; [rewrite <- Fc; exact PCN|].
  split; [rewrite <- Fo; clear - POUT; unfold zlen, zlength in *; lia|].
  split.
  { destruct (post_zs_head m m' S ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2 _ _ _ _ (zr_strm zr0) (addr (ii_s i))
                AddrU.f_zcalloc AddrU.f_zcfree ZH G WM IZ0) as (p1' & p2' & ZH').
    exists p1', p2'. exact ZH'. }
  split.
  { apply (post_out m m' no w (zr_output zr0) WIN WM).
    - rewrite <- Fo. clear - POUT. unfold zlen, zlength in *. lia.
    - rewrite Eo. intros x Hx. apply UNT. rewrite EN. exact Hx.
    - rewrite Eo. exact HLD'. }
  split; [rewrite Eo; exact BYT|].
  split.
  { unfold zriUI. cbn [ii_x ii_z ii_s ii_w]. split; [| split; [exact WN|]].
    - unfold zriSU, srepS. split; [exact SM'|]. exists t'. split; [exact SQ'|].
      exact SAt'.
    - (* 1.4 (as the plain IInflPostP): inflate keeps wbits 15 *)
      pose proof (IRealSWb.inflate_p_wb15 ivar_ref eq_refl None (ii_x i) zc Z_NO_FLUSH WB15) as (E15 & _).
      rewrite EX0 in E15. exact E15. }
  split.
  { unfold iblocks. cbn [ii_x ii_s ii_w]. destruct (ii_w i); [rewrite WLX|]; reflexivity. }
  (* strm->msg *)
  pose proof SAt' as (ZP' & _). destruct ZP' as ((msgp' & jdt' & jrs' & MO' & CL') & _).
  pose proof (GzContractsRs.rw_cells_app_rs DUImg.psegs m' (S + 48) [C8 (wz msgp')] _ CL') as (CL0 & _).
  unfold ZSTREAM_PUB. unfold IRealS.imsg.
  destruct MO' as [(E1 & E2)|(E1 & E2)].
  - rewrite E1. change (IRealP.imsg MSG_NULL) with (@None (list Z)). rewrite E2 in CL0. exact CL0.
  - destruct (msg_post m' (zs_msg (zr_strm zr0)) MI' E1) as (bs & IM & CS & RO & LB & SL). rewrite IM.
    exists (msgaU (zs_msg (zr_strm zr0))). rewrite <- E2. split; [exact CL0|]. rewrite E2.
    split; [exact CS|]. split; [exact RO|]. split; [exact LB| exact SL].
Qed.

(** the granted window: gzio's model run at IB_WINDOW with the block's bytes [g1], the twin's walk with [g2]; the new
    block [pw] of [n] bytes (malloc's) holds the window *)
Lemma postW : forall (m m' : mem) S ni no (i : istate ptr) (inb w : list Z) (jdt : list byte) (t : inflate_state) p1 p2 nout
    (pw : ptr) (n : Z) (g1 g2 : Z -> Z) s0 zr0 ask0 t' zr2 ask2,
  ii_w i = None -> is_wbits (ii_x i) = 15 ->
  snd (inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) = Some n ->
  inflate_p ivar_ref (Some (IB_WINDOW, g1)) (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH = ((s0, zr0), ask0) ->
  inflate_p ivar_ref (Some (IB_WINDOW, g2)) t (InflateIeqApi.zc_dt (izc i inb (zlen w)) (dt_of jdt)) Z_NO_FLUSH
    = ((t', zr2), ask2) ->
  smodS (ii_x i) -> InflateIeq.SEQ (ii_x i) t ->
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S (ii_z i) t (addr (ii_s i)) 0 ->
  InflateInvC.UIc t -> InflateInvW.WCL t ->
  rw_cells DUImg.psegs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2) ->
  u8arr DUImg.psegs m no (gz_bytes w) ->
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 -> - 2 ^ 31 <= dt_of jdt < 2 ^ 31 ->
  GzIL.InflPostR2U.RG [(S, S + 112); (addr (ii_s i), addr (ii_s i) + 7176); (no, no + zlen w)] m m' -> mem_inv DUImg.psegs m' ->
  (forall x, no + nout <= x < no + zlen w -> m' (wa x) = m (wa x)) ->
  0 < addr pw -> placedU (addr pw) n -> addr pw + n <= 2 ^ 47 -> wr_at DUImg.psegs m' (addr pw) n ->
  (S + 112 <= addr pw \/ addr pw + n <= S) -> (addr (ii_s i) + 7176 <= addr pw \/ addr pw + n <= addr (ii_s i)) ->
  nout = zlength (zr_output zr2) ->
  FlInf6u.FL_IREP m' (FlGen6u.IP S (addr (ii_s i)) (addr pw)) t' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S (ni + zr_consumed zr2) (zlen inb - zr_consumed zr2) (no + nout) (zlen w - nout)
                    (zr_strm zr2) (addr (ii_s i)) AddrU.f_zcalloc AddrU.f_zcfree ->
  ExSmallIface.holds DUImg.psegs m' no (zr_output zr2) ->
  let '(i', used, outb, rc, msg) := ifin i (Some pw) (s0, zr0) in
  rc = zr_rc zr2 /\ in_int rc /\ MgU.GzR.GzReadCallsG.inflate_rcs rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w
  /\ (exists p1' p2', rw_cells DUImg.psegs m' S (zs_head (ni + used) (zlen inb - used) (i_tin i') (no + zlen outb)
                                                  (zlen w - zlen outb) (i_tout i') p1' p2'))
  /\ u8arr DUImg.psegs m' no (gz_bytes (lput w 0 outb)) /\ Forall (fun c => 0 <= c < 256) outb
  /\ zriUI addr m' S i'
  /\ iblocks i' = iblocks i ++ [(pw, n)]
  /\ match msg with
     | None => rw_cells DUImg.psegs m' (S + ZSTREAM_PUB) [C8 (wz 0)]
     | Some bs => exists P, rw_cells DUImg.psegs m' (S + ZSTREAM_PUB) [C8 (wz P)] /\ cstr DUImg.psegs m' P bs
                   /\ ro_bytes DUImg.psegs P (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
                   /\ exists sl, ro_bytes DUImg.psegs (P + zlen bs + 1) sl /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                 /\ P + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64
     end.
Proof.
  intros m m' S ni no i inb w jdt t p1 p2 nout pw n g1 g2 s0 zr0 ask0 t' zr2 ask2 EW0 WB15 ASK EX0 EX2 SM SQ SAt UT WT ZH WIN HW
         HN DTR RGm MI' UNT PW0 PWP PW47 WRW APS APA EN IR' ZS' HLD'.
  destruct SM as (UX & WX & BX & LXX).
  pose proof SAt as (ZP & H0 & W6 & NS & _ & _ & _ & _ & _ & RG & _ & _ & _).
  pose proof ZP as ((msgp & jdt0 & jrs & MO & _) & ZR). unfold zrngS in ZR. destruct ZR as (RA & RTI & RTO).
  set (zc := izc i inb (zlen w)) in *. set (d := dt_of jdt) in *. set (zc' := InflateIeqApi.zc_dt zc d) in *.
  assert (LNI : zlength (zc_input zc') = zlen inb).
  { unfold zc', zc, izc, InflateIeqApi.zc_dt, zlength, zlen. cbn [zc_input]. rewrite length_map. reflexivity. }
  assert (ZC2 : InflateInvCall.zcall_ok zc').
  { unfold InflateInvCall.zcall_ok. rewrite LNI.
    unfold zc', zc, izc, InflateIeqApi.zc_dt, InflateIeqApi.zs_with_dt.
    cbn [zc_input zc_avail_out zc_strm zs_total_in zs_total_out zs_adler zs_data_type].
    split; [apply Forall_map, Forall_forall; intros v _; apply Z.mod_pos_bound; clear; lia|].
    split; [clear - HN; unfold zlen in *; lia|].
    split; [clear - HW; lia|]. split; [exact RTI|]. split; [exact RTO|]. split; [exact RA| exact DTR]. }
  assert (N4 : zlength (zc_input zc') + 4 < 2 ^ 32) by (rewrite LNI; clear - HN; lia).
  destruct (model_W (ii_x i) t zc d g1 g2 s0 zr0 ask0 t' zr2 ask2 UX WX SQ ZC2 EX0 EX2) as (zr0' & EX0' & D2 & EA & SQ' & ZD).
  destruct (zrdt_fields _ _ D2) as (Fc & Fo & Fr & Fti & Fto & Fad & Fms).
  destruct ZD as (Zr & Zc & Zo & Zti & Zto & Zad & Zms).
  assert (Ec : zr_consumed zr0 = zr_consumed zr2) by congruence.
  assert (Eo : zr_output zr0 = zr_output zr2) by congruence.
  assert (Er : zr_rc zr0 = zr_rc zr2) by congruence.
  assert (Eti : zs_total_in (zr_strm zr0) = zs_total_in (zr_strm zr2)) by congruence.
  assert (Eto : zs_total_out (zr_strm zr0) = zs_total_out (zr_strm zr2)) by congruence.
  assert (Ead : zs_adler (zr_strm zr0) = zs_adler (zr_strm zr2)) by congruence.
  assert (Ems : zs_msg (zr_strm zr0) = zs_msg (zr_strm zr2)) by congruence.
  pose proof (InflateCall.inflate_p_post ivar_ref (Some (IB_WINDOW, g1)) (ii_x i) zc' Z_NO_FLUSH UX ZC2 WX) as PO.
  rewrite EX0' in PO. cbn [fst snd] in PO. destruct PO as (_ & ZOK & PCN & POUT & PRC & _ & _).
  unfold InflateInvCall.zret_ok in ZOK. destruct ZOK as (_ & ZTI & ZTO & ZAD & _).
  rewrite LNI in PCN. change (zc_avail_out zc') with (zlen w) in POUT.
  pose proof (InflateResultR.infl_result_ok_uic ivar_ref (Some (IB_WINDOW, g2)) t zc' Z_NO_FLUSH
                ltac:(rewrite (iset_head0 t H0); exact UT) WT ZC2 N4) as RES.
  cbv zeta in RES. rewrite EX2 in RES. cbn [fst snd] in RES. destruct RES as (_ & _ & _ & _ & _ & BYT & MSGR).
  (* the window's length: the ask, for the model and (by SEQ) for the twin *)
  destruct (InflateWinLenSR.inflate_p_wl_some ivar_ref IB_WINDOW g1 (ii_x i) zc Z_NO_FLUSH n ASK) as (WLX & _).
  rewrite EX0 in WLX. cbn [fst] in WLX.
  assert (WLT : arr_len (is_window t') = n).
  { pose proof SQ' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). rewrite E. exact WLX. }
  pose proof (InflatePostR.inflate_p_wn ivar_ref (Some (IB_WINDOW, g2)) t zc' Z_NO_FLUSH NS) as WNT. cbv zeta in WNT.
  rewrite EX2 in WNT. cbn [fst] in WNT. destruct WNT as (WNw & WNm).
  pose proof (InfcCall.postc ivar_ref (Some (IB_WINDOW, g2)) t zc' Z_NO_FLUSH UT ZC2 N4 WT) as UT'. rewrite EX2 in UT'.
  cbn [fst] in UT'.
  pose proof (InflateSmodR.smod_inflate_ref (Some (IB_WINDOW, g1)) (ii_x i) zc' Z_NO_FLUSH UX WX BX LXX ZC2 N4) as SM'.
  cbv zeta in SM'. rewrite EX0' in SM'. cbn [fst] in SM'.
  assert (IZ0 : FlGen6u.izs_cells FlInf6u.FL_MSGA m' S (ni + zr_consumed zr0) (zlen inb - zr_consumed zr0)
                  (no + zlen (zr_output zr0)) (zlen w - zlen (zr_output zr0)) (zr_strm zr0) (addr (ii_s i))
                  AddrU.f_zcalloc AddrU.f_zcfree).
  { rewrite Ec, Eo. replace (zlen (zr_output zr2)) with nout by (rewrite EN; reflexivity).
    exact (izs_cells_eq m' S _ _ _ _ (zr_strm zr2) (zr_strm zr0) _ _ _ Eti Eto Ems Ead ZS'). }
  assert (MR0 : zs_msg (zr_strm zr0) = MSG_NULL \/ 10 <= zs_msg (zr_strm zr0) <= 27).
  { rewrite Ems. destruct MSGR as [E|E]; [| right; exact E].
    rewrite E. unfold zc', InflateIeqApi.zc_dt, InflateIeqApi.zs_with_dt. cbn [zc_strm zs_msg].
    unfold zc, izc. cbn [zc_strm]. destruct MO as [(E1 & _)|(E1 & _)]; [left; exact E1| right; exact E1]. }
  assert (ZR0 : zrngS (zr_strm zr0)).
  { unfold zrngS. rewrite <- Fti, <- Fto, <- Fad. split; [exact ZAD|]. split; [exact ZTI| exact ZTO]. }
  assert (RGsb : GzIL.InflPostR2U.RG [(addr (ii_s i), addr (ii_s i) + 7176); (S + 48, S + 112)] m m').
  { eapply GzIL.InflPostR2U.RG_sub; [exact RGm|]. intros q Hq Ho. apply Hq. cbn in Ho |- *.
    destruct Ho as (O1 & O2 & _). split; [exact O2|]. split; [intros X; apply O1; clear - X; lia| exact I]. }
  assert (RGh : GzIL.InflPostR2U.RG [(S, S + 48)] m m').
  { eapply GzIL.InflPostR2U.RG_sub; [exact RGm|]. intros q Hq Ho. apply Hq. cbn in Ho |- *.
    destruct Ho as (O1 & _). split; [intros X; apply O1; clear - X; lia| exact I]. }
  assert (RGo : GzIL.InflPostR2U.RG [(no, no + zlen w)] m m').
  { eapply GzIL.InflPostR2U.RG_sub; [exact RGm|]. intros q Hq Ho. apply Hq. cbn in Ho |- *.
    destruct Ho as (_ & _ & O3 & _). split; [exact O3| exact I]. }
  pose proof (GzIL.InflPostR2U.post_srep_atW_r m m' S (ii_z i) (zr_strm zr0) t t' (addr (ii_s i)) (addr pw) _ _ _ _ SAt RGsb IR'
                IZ0 MR0 ZR0 UT' ltac:(rewrite WNw; exact W6) WNm ltac:(clear - PW0; lia)
                ltac:(rewrite WLT; exact PWP) ltac:(rewrite WLT; exact PW47) ltac:(rewrite WLT; exact WRW)
                ltac:(rewrite WLT; exact APS) ltac:(rewrite WLT; exact APA)) as SAt'.
  unfold ifin. cbv beta iota zeta.
  rewrite Er.
  destruct (rcs_of_IRCS (zr_rc zr0') PRC) as (RI & RR). rewrite <- Zr in RI, RR.
  split; [reflexivity|]. split; [exact RI|]. split; [exact RR|].
  split; [rewrite <- Fc; exact PCN|].
  split; [rewrite <- Fo; clear - POUT; unfold zlen, zlength in *; lia|].
  split.
  { destruct (GzIL.InflPostR2U.post_zs_head_r m m' S ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2 _ _ _ _ (zr_strm zr0)
                (addr (ii_s i)) AddrU.f_zcalloc AddrU.f_zcfree ZH RGh IZ0) as (p1' & p2' & ZH').
    exists p1', p2'. exact ZH'. }
  split.
  { apply (GzIL.InflPostR2U.post_out_r m m' no w (zr_output zr0) WIN RGo).
    - rewrite <- Fo. clear - POUT. unfold zlen, zlength in *. lia.
    - rewrite Eo. intros x Hx. apply UNT. rewrite EN. exact Hx.
    - rewrite Eo. exact HLD'. }
  split; [rewrite Eo; exact BYT|].
  split.
  { unfold zriUI. cbn [ii_x ii_z ii_s ii_w]. split; [| split].
    - unfold zriSU, srepS. split; [exact SM'|]. exists t'. split; [exact SQ'|]. exact SAt'.
    - intros pw' E. injection E as <-. clear - PW0. lia.
    - (* 1.4 (unit-d A2): inflate keeps wbits 15 *)
      pose proof (IRealSWb.inflate_p_wb15 ivar_ref eq_refl (Some (IB_WINDOW, g1)) (ii_x i) zc Z_NO_FLUSH WB15) as (E15 & _).
      rewrite EX0 in E15. exact E15. }
  split.
  { unfold iblocks. cbn [ii_x ii_s ii_w]. rewrite EW0, WLX. reflexivity. }
  pose proof SAt' as (ZP' & _). destruct ZP' as ((msgp' & jdt' & jrs' & MO' & CL') & _).
  pose proof (GzContractsRs.rw_cells_app_rs DUImg.psegs m' (S + 48) [C8 (wz msgp')] _ CL') as (CL0 & _).
  unfold ZSTREAM_PUB. unfold IRealS.imsg.
  destruct MO' as [(E1 & E2)|(E1 & E2)].
  - rewrite E1. change (IRealP.imsg MSG_NULL) with (@None (list Z)). rewrite E2 in CL0. exact CL0.
  - destruct (msg_post m' (zs_msg (zr_strm zr0)) MI' E1) as (bs & IM & CS & RO & LB & SL). rewrite IM.
    exists (msgaU (zs_msg (zr_strm zr0))). rewrite <- E2. split; [exact CL0|]. rewrite E2.
    split; [exact CS|]. split; [exact RO|]. split; [exact LB| exact SL].
Qed.

End PostR.

(** the denied window: gzio's model call (the binary's MEM return, IRealS.inflate_den) against the twin's walk *)
Lemma model_D : forall x t zc d s0 zr0 t' zr2,
  InflateInvCall.UI x -> InflateInvW.WCL x -> InflateIeq.SEQ x t ->
  InflateInvCall.zcall_ok (InflateIeqApi.zc_dt zc d) ->
  inflate_den ivar_ref x zc Z_NO_FLUSH = (s0, zr0) ->
  inflate_den ivar_ref t (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH = (t', zr2) ->
  exists zr0', inflate_den ivar_ref x (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH = (s0, zr0')
    /\ InflateDtOblivP.zrdt zr0' = InflateDtOblivP.zrdt zr0
    /\ InflateIeq.SEQ s0 t' /\ InflateIeqApi.zret_dteq zr0' zr2.
Proof.
  intros x t zc d s0 zr0 t' zr2 U W SQ ZC E0 E2.
  pose proof (IRealSCong.inflate_den_dt d x zc Z_NO_FLUSH) as (D1' & D2').
  change (InflateDtOblivP.zcdt d zc) with (InflateIeqApi.zc_dt zc d) in D1', D2'.
  rewrite E0 in D1', D2'. cbn [fst snd] in D1', D2'.
  destruct (inflate_den ivar_ref x (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH) as [s0x zr0'] eqn:E0'.
  cbn [fst snd] in D1', D2'. subst s0x.
  pose proof (IRealSCong.inflate_den_cong x t (InflateIeqApi.zc_dt zc d) d Z_NO_FLUSH U ZC W SQ) as C.
  unfold InflateIeqApi.RZS in C.
  change (InflateIeqApi.zc_dt (InflateIeqApi.zc_dt zc d) d) with (InflateIeqApi.zc_dt zc d) in C.
  rewrite E0', E2 in C. cbn [fst snd] in C. destruct C as (C1 & C2).
  exists zr0'. split; [reflexivity|]. split; [exact D1'|]. split; [exact C2| exact C1].
Qed.

Section PostD.
Context {ptr : Type}.
Variable addr : ptr -> Z.
(** inflate_den's post, in the shapes of the inflate_p facts the R case uses (asked of         22:37Z) *)
Hypothesis D1 : forall s zc flush, InflateInvCall.UI s -> InflateInvCall.zcall_ok zc -> InflateInvW.WCL s ->
  InflateInvCall.UI (fst (inflate_den ivar_ref s zc flush)) /\ InflateCall.IPOST zc (snd (inflate_den ivar_ref s zc flush)).
Hypothesis D2 : forall s zc flush, InflateInvCall.UI s -> InflateInvW.WCL s -> is_bits s <= 39 -> InflateCarDef.LXSw s ->
  InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  snd (inflate_p ivar_ref None s zc flush) <> None ->   (*         23:08Z: the denied call asked for a window *)
  let s' := fst (inflate_den ivar_ref s zc flush) in
  InflateInvCall.UI s' /\ InflateInvW.WCL s' /\ is_bits s' <= 39 /\ InflateCarDef.LXSw s'.
Hypothesis D3 : forall s zc flush, InflateInvC.UIc s -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s -> InflateInvC.UIc (fst (inflate_den ivar_ref s zc flush)).
Hypothesis D4 : forall s zc flush, InflateInvC.UIc (iset_head s 0) -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
  zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let rM := snd (inflate_den ivar_ref s zc flush) in
  0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
  /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
  /\ Forall (fun b => 0 <= b < 256) (zr_output rM)
  /\ (zs_msg (zr_strm rM) = zs_msg (zc_strm zc) \/ 10 <= zs_msg (zr_strm rM) <= 27).
Hypothesis D5 : forall s zc flush, is_mode s <> SYNC ->
  let s' := fst (inflate_den ivar_ref s zc flush) in is_wrap s' = is_wrap s /\ is_mode s' <> SYNC.
Hypothesis D6 : forall s zc flush, arr_len (is_window (fst (inflate_den ivar_ref s zc flush))) = arr_len (is_window s).

Lemma postD : forall (m m' : mem) S ni no (i : istate ptr) (inb w : list Z) (jdt : list byte) (t : inflate_state) p1 p2 nout
    s0 zr0 t' zr2,
  ii_w i = None -> is_wbits (ii_x i) = 15 ->
  snd (inflate_p ivar_ref None (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH) <> None ->
  inflate_den ivar_ref (ii_x i) (izc i inb (zlen w)) Z_NO_FLUSH = (s0, zr0) ->
  inflate_den ivar_ref t (InflateIeqApi.zc_dt (izc i inb (zlen w)) (dt_of jdt)) Z_NO_FLUSH = (t', zr2) ->
  smodS (ii_x i) -> InflateIeq.SEQ (ii_x i) t ->
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S (ii_z i) t (addr (ii_s i)) 0 ->
  InflateInvC.UIc t -> InflateInvW.WCL t ->
  rw_cells DUImg.psegs m S (zs_head ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2) ->
  u8arr DUImg.psegs m no (gz_bytes w) ->
  0 < zlen w < 2 ^ 31 -> zlen inb + 4 < 2 ^ 31 -> - 2 ^ 31 <= dt_of jdt < 2 ^ 31 ->
  GzIL.InflPostR2U.RG [(S, S + 112); (addr (ii_s i), addr (ii_s i) + 7176); (no, no + zlen w)] m m' -> mem_inv DUImg.psegs m' ->
  (forall x, no + nout <= x < no + zlen w -> m' (wa x) = m (wa x)) ->
  nout = zlength (zr_output zr2) ->
  FlInf6u.FL_IREP m' (FlGen6u.IP S (addr (ii_s i)) 0) t' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S (ni + zr_consumed zr2) (zlen inb - zr_consumed zr2) (no + nout) (zlen w - nout)
                    (zr_strm zr2) (addr (ii_s i)) AddrU.f_zcalloc AddrU.f_zcfree ->
  ExSmallIface.holds DUImg.psegs m' no (zr_output zr2) ->
  let '(i', used, outb, rc, msg) := ifin i None (s0, zr0) in
  rc = zr_rc zr2 /\ in_int rc /\ MgU.GzR.GzReadCallsG.inflate_rcs rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w
  /\ (exists p1' p2', rw_cells DUImg.psegs m' S (zs_head (ni + used) (zlen inb - used) (i_tin i') (no + zlen outb)
                                                  (zlen w - zlen outb) (i_tout i') p1' p2'))
  /\ u8arr DUImg.psegs m' no (gz_bytes (lput w 0 outb)) /\ Forall (fun c => 0 <= c < 256) outb
  /\ zriUI addr m' S i'
  /\ iblocks i' = iblocks i
  /\ match msg with
     | None => rw_cells DUImg.psegs m' (S + ZSTREAM_PUB) [C8 (wz 0)]
     | Some bs => exists P, rw_cells DUImg.psegs m' (S + ZSTREAM_PUB) [C8 (wz P)] /\ cstr DUImg.psegs m' P bs
                   /\ ro_bytes DUImg.psegs P (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
                   /\ exists sl, ro_bytes DUImg.psegs (P + zlen bs + 1) sl /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                 /\ P + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64
     end.
Proof.
  intros m m' S ni no i inb w jdt t p1 p2 nout s0 zr0 t' zr2 EW0 WB15 ASK EX0 EX2 SM SQ SAt UT WT ZH WIN HW
         HN DTR RGm MI' UNT EN IR' ZS' HLD'.
  destruct SM as (UX & WX & BX & LXX).
  pose proof SAt as (ZP & H0 & W6 & NS & _ & _ & _ & _ & _ & RG & _ & _ & _).
  pose proof ZP as ((msgp & jdt0 & jrs & MO & _) & ZR). unfold zrngS in ZR. destruct ZR as (RA & RTI & RTO).
  set (zc := izc i inb (zlen w)) in *. set (d := dt_of jdt) in *. set (zc' := InflateIeqApi.zc_dt zc d) in *.
  assert (LNI : zlength (zc_input zc') = zlen inb).
  { unfold zc', zc, izc, InflateIeqApi.zc_dt, zlength, zlen. cbn [zc_input]. rewrite length_map. reflexivity. }
  assert (ZC2 : InflateInvCall.zcall_ok zc').
  { unfold InflateInvCall.zcall_ok. rewrite LNI.
    unfold zc', zc, izc, InflateIeqApi.zc_dt, InflateIeqApi.zs_with_dt.
    cbn [zc_input zc_avail_out zc_strm zs_total_in zs_total_out zs_adler zs_data_type].
    split; [apply Forall_map, Forall_forall; intros v _; apply Z.mod_pos_bound; clear; lia|].
    split; [clear - HN; unfold zlen in *; lia|].
    split; [clear - HW; lia|]. split; [exact RTI|]. split; [exact RTO|]. split; [exact RA| exact DTR]. }
  assert (N4 : zlength (zc_input zc') + 4 < 2 ^ 32) by (rewrite LNI; clear - HN; lia).
  destruct (model_D (ii_x i) t zc d s0 zr0 t' zr2 UX WX SQ ZC2 EX0 EX2) as (zr0' & EX0' & D2' & SQ' & ZD).
  destruct (zrdt_fields _ _ D2') as (Fc & Fo & Fr & Fti & Fto & Fad & Fms).
  destruct ZD as (Zr & Zc & Zo & Zti & Zto & Zad & Zms).
  assert (Ec : zr_consumed zr0 = zr_consumed zr2) by congruence.
  assert (Eo : zr_output zr0 = zr_output zr2) by congruence.
  assert (Er : zr_rc zr0 = zr_rc zr2) by congruence.
  assert (Eti : zs_total_in (zr_strm zr0) = zs_total_in (zr_strm zr2)) by congruence.
  assert (Eto : zs_total_out (zr_strm zr0) = zs_total_out (zr_strm zr2)) by congruence.
  assert (Ead : zs_adler (zr_strm zr0) = zs_adler (zr_strm zr2)) by congruence.
  assert (Ems : zs_msg (zr_strm zr0) = zs_msg (zr_strm zr2)) by congruence.
  pose proof (D1 (ii_x i) zc' Z_NO_FLUSH UX ZC2 WX) as PO.
  rewrite EX0' in PO. cbn [fst snd] in PO. destruct PO as (_ & ZOK & PCN & POUT & PRC & _ & _).
  unfold InflateInvCall.zret_ok in ZOK. destruct ZOK as (_ & ZTI & ZTO & ZAD & _).
  rewrite LNI in PCN. change (zc_avail_out zc') with (zlen w) in POUT.
  pose proof (D4 t zc' Z_NO_FLUSH ltac:(rewrite (iset_head0 t H0); exact UT) WT ZC2 N4) as RES.
  cbv zeta in RES. rewrite EX2 in RES. cbn [fst snd] in RES. destruct RES as (_ & _ & _ & _ & _ & BYT & MSGR).
  pose proof (D6 t zc' Z_NO_FLUSH) as WLT. rewrite EX2 in WLT. cbn [fst] in WLT.
  pose proof (D5 t zc' Z_NO_FLUSH NS) as WNT. cbv zeta in WNT. rewrite EX2 in WNT. cbn [fst] in WNT.
  destruct WNT as (WNw & WNm).
  pose proof (D3 t zc' Z_NO_FLUSH UT ZC2 N4 WT) as UT'. rewrite EX2 in UT'. cbn [fst] in UT'.
  assert (ASK' : snd (inflate_p ivar_ref None (ii_x i) (InflateIeqApi.zc_dt zc d) Z_NO_FLUSH) <> None).
  { pose proof (InflateDtOblivP.inflate_p_dt d ivar_ref None (ii_x i) zc Z_NO_FLUSH) as (_ & _ & E3).
    cbv zeta in E3. change (InflateDtOblivP.zcdt d zc) with (InflateIeqApi.zc_dt zc d) in E3.
    rewrite E3. exact ASK. }
  pose proof (D2 (ii_x i) zc' Z_NO_FLUSH UX WX BX LXX ZC2 N4 ASK') as SM'.
  cbv zeta in SM'. rewrite EX0' in SM'. cbn [fst] in SM'.
  assert (IZ0 : FlGen6u.izs_cells FlInf6u.FL_MSGA m' S (ni + zr_consumed zr0) (zlen inb - zr_consumed zr0)
                  (no + zlen (zr_output zr0)) (zlen w - zlen (zr_output zr0)) (zr_strm zr0) (addr (ii_s i))
                  AddrU.f_zcalloc AddrU.f_zcfree).
  { rewrite Ec, Eo. replace (zlen (zr_output zr2)) with nout by (rewrite EN; reflexivity).
    exact (izs_cells_eq m' S _ _ _ _ (zr_strm zr2) (zr_strm zr0) _ _ _ Eti Eto Ems Ead ZS'). }
  assert (MR0 : zs_msg (zr_strm zr0) = MSG_NULL \/ 10 <= zs_msg (zr_strm zr0) <= 27).
  { rewrite Ems. destruct MSGR as [E|E]; [| right; exact E].
    rewrite E. unfold zc', InflateIeqApi.zc_dt, InflateIeqApi.zs_with_dt. cbn [zc_strm zs_msg].
    unfold zc, izc. cbn [zc_strm]. destruct MO as [(E1 & _)|(E1 & _)]; [left; exact E1| right; exact E1]. }
  assert (ZR0 : zrngS (zr_strm zr0)).
  { unfold zrngS. rewrite <- Fti, <- Fto, <- Fad. split; [exact ZAD|]. split; [exact ZTI| exact ZTO]. }
  assert (RGsb : GzIL.InflPostR2U.RG [(addr (ii_s i), addr (ii_s i) + 7176); (S + 48, S + 112)] m m').
  { eapply GzIL.InflPostR2U.RG_sub; [exact RGm|]. intros q Hq Ho. apply Hq. cbn in Ho |- *.
    destruct Ho as (O1 & O2 & _). split; [exact O2|]. split; [intros X; apply O1; clear - X; lia| exact I]. }
  assert (RGh : GzIL.InflPostR2U.RG [(S, S + 48)] m m').
  { eapply GzIL.InflPostR2U.RG_sub; [exact RGm|]. intros q Hq Ho. apply Hq. cbn in Ho |- *.
    destruct Ho as (O1 & _). split; [intros X; apply O1; clear - X; lia| exact I]. }
  assert (RGo : GzIL.InflPostR2U.RG [(no, no + zlen w)] m m').
  { eapply GzIL.InflPostR2U.RG_sub; [exact RGm|]. intros q Hq Ho. apply Hq. cbn in Ho |- *.
    destruct Ho as (_ & _ & O3 & _). split; [exact O3| exact I]. }
  pose proof (GzIL.InflPostR2U.post_srep_at0_r m m' S (ii_z i) (zr_strm zr0) t t' (addr (ii_s i)) _ _ _ _ SAt RGsb IR'
                IZ0 MR0 ZR0 UT' ltac:(rewrite WNw; exact W6) WNm WLT) as SAt'.
  unfold ifin. cbv beta iota zeta.
  rewrite Er.
  destruct (rcs_of_IRCS (zr_rc zr0') PRC) as (RI & RR). rewrite <- Zr in RI, RR.
  split; [reflexivity|]. split; [exact RI|]. split; [exact RR|].
  split; [rewrite <- Fc; exact PCN|].
  split; [rewrite <- Fo; clear - POUT; unfold zlen, zlength in *; lia|].
  split.
  { destruct (GzIL.InflPostR2U.post_zs_head_r m m' S ni (zlen inb) (i_tin i) no (zlen w) (i_tout i) p1 p2 _ _ _ _ (zr_strm zr0)
                (addr (ii_s i)) AddrU.f_zcalloc AddrU.f_zcfree ZH RGh IZ0) as (p1' & p2' & ZH').
    exists p1', p2'. exact ZH'. }
  split.
  { apply (GzIL.InflPostR2U.post_out_r m m' no w (zr_output zr0) WIN RGo).
    - rewrite <- Fo. clear - POUT. unfold zlen, zlength in *. lia.
    - rewrite Eo. intros x Hx. apply UNT. rewrite EN. exact Hx.
    - rewrite Eo. exact HLD'. }
  split; [rewrite Eo; exact BYT|].
  split.
  { unfold zriUI. cbn [ii_x ii_z ii_s ii_w]. split; [| split].
    - unfold zriSU, srepS. split; [exact SM'|]. exists t'. split; [exact SQ'|]. exact SAt'.
    - intros pw' E. discriminate E.
    - (* 1.4 (unit-d A2): the denied call keeps wbits 15 *)
      pose proof (IRealSL.inflate_den_wb15 (ii_x i) zc Z_NO_FLUSH WB15) as (E15 & _).
      rewrite EX0 in E15. exact E15. }
  split.
  { unfold iblocks. cbn [ii_x ii_s ii_w]. rewrite EW0. reflexivity. }
  pose proof SAt' as (ZP' & _). destruct ZP' as ((msgp' & jdt' & jrs' & MO' & CL') & _).
  pose proof (GzContractsRs.rw_cells_app_rs DUImg.psegs m' (S + 48) [C8 (wz msgp')] _ CL') as (CL0 & _).
  unfold ZSTREAM_PUB. unfold IRealS.imsg.
  destruct MO' as [(E1 & E2)|(E1 & E2)].
  - rewrite E1. change (IRealP.imsg MSG_NULL) with (@None (list Z)). rewrite E2 in CL0. exact CL0.
  - destruct (msg_post m' (zs_msg (zr_strm zr0)) MI' E1) as (bs & IM & CS & RO & LB & SL). rewrite IM.
    exists (msgaU (zs_msg (zr_strm zr0))). rewrite <- E2. split; [exact CL0|]. rewrite E2.
    split; [exact CS|]. split; [exact RO|]. split; [exact LB| exact SL].
Qed.

End PostD.
