(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of InflPostW.v (md5 9ee60c04), made by
(* sizeof_args: 7160 -> 7176 (zl14-ubsan) *)
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, granted window; gzio): GzIL/InflPostU.post_srep_at for the call that allocated the
   window. The entry's rep has no window (W = 0); the exit's has the new block at W', which malloc handed out writable,
   placed off the image, below 2^47 and apart from the stream and the state block. The rest is post_srep_at's proof:
   the z_stream from post_zspriv, the scalars, tables and window cells from the walk's FL_IREP, the ranges from UIc.
   NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Step Image Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateInvC InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSBr IInstRU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require Import InflPreU InflPostU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section PostW.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma post_srep_atW : forall (m m' : mem) S z z' t t' As W' ni' ai' no' ao',
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S z t As 0 ->
  grows m m' -> wmono DUImg.psegs m m' ->
  FlInf6u.FL_IREP m' (FlGen6u.IP S As W') t' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S ni' ai' no' ao' z' As AddrU.f_zcalloc AddrU.f_zcfree ->
  (zs_msg z' = MSG_NULL \/ 10 <= zs_msg z' <= 27) -> zrngS z' ->
  InflateInvC.UIc t' -> is_wrap t' = 6 -> is_mode t' <> SYNC ->
  W' <> 0 -> placedU W' (arr_len (is_window t')) -> W' + arr_len (is_window t') <= 2 ^ 47 ->
  wr_at DUImg.psegs m' W' (arr_len (is_window t')) ->
  (S + 112 <= W' \/ W' + arr_len (is_window t') <= S) ->
  (As + 7176 <= W' \/ W' + arr_len (is_window t') <= As) ->
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m' S z' t' As W'.
Proof.
  intros m m' S z z' t t' As W' ni' ai' no' ao' (ZP & H0 & W6 & NS & SC & CL & CW & CC & CWn & RG & WR & AP & IV)
         G WM IR' IZ' MR ADL U' W6' NS' HW0 PW W47 WRW APS APA.
  pose proof U' as ((SR' & BH' & WN') & _).
  pose proof SR' as SR0. unfold SRNGq in SR0.
  destruct SR0 as (_ & _ & _ & _ & _ & _ & _ & _ & Wb' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & Hd' & _ & Ws1' & Ws2' & _).
  destruct IR' as ((SC' & CL' & CW' & CC' & CWn' & WB' & WL') & _ & _). cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in *.
  destruct WR as (WRs & _ & WRp). destruct IV as (S8 & PS & S47 & PP & P8 & P47 & _ & _ & _ & _ & _).
  unfold srepS_at.
  split; [exact (post_zspriv m m' S ni' ai' no' ao' z z' As ZP G WM IZ' MR ADL)|].
  split; [exact Hd'|]. split; [exact W6'|]. split; [exact NS'|].
  split; [exact SC'|]. split; [exact CL'|]. split; [exact CW'|]. split; [exact CC'|].
  split; [exact CWn'|].
  split; [exact (isk_rangesS_of_uic t' U')|].
  split.
  { unfold isk_wrS.
    split; [exact (wr_at_transport DUImg.psegs m m' As _ WRs WM)|].
    split; [intros _; exact WRW| exact (wr_at_transport DUImg.psegs m m' (S + 48) _ WRp WM)]. }
  split.
  { unfold isk_apartS in *. destruct AP as (AP1 & _). split; [exact AP1|].
    intros _. unfold IS_SIZE_S. change ISLayout.isl_SIZE with 7176. split; [exact APS| exact APA]. }
  unfold isk_invS.
  split; [exact S8|]. split; [exact PS|]. split; [exact S47|]. split; [exact PP|]. split; [exact P8|]. split; [exact P47|].
  split; [exact WB'|].
  split.
  { intros _. split; [destruct Wb' as [X|X]; [rewrite X; lia| lia]|]. split; [exact (WL' HW0)|].
    split; [exact PW| exact W47]. }
  split.
  { destruct (is_window_blk t') as [b|] eqn:EB.
    - destruct WN' as (WL2 & [WS0|WS0]); [left; exact WS0| right].
      split; [exact HW0| rewrite WL2; exact WS0].
    - left. exact (proj2 WN'). }
  split; [exact Ws1'| exact Ws2'].
Qed.

End PostW.
