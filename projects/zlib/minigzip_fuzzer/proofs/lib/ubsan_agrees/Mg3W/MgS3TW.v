(** * Mg3W.MgS3TW — one LLVMFuzzerTestOneInput never fails a massert and returns 0, over a TD record whose IN_NAME
      unlink may fail (mgz-ag1, 2026-11-25)

    Mg3/MgS3T's [td_fuzz_one_nl] with TD_unlink_in's post less its removal conjunct (Mg3W/MgS3CW), and
    file_uncompress from Mg3W/MgS3UW: [IU] (IN_NAME's read open binds nothing, or a file holding a prefix of the
    input) is no longer carried from file_compress; it comes from file_uncompress's 0 result, which is the only
    result after which the fixed harness reads IN_NAME back (MgH/MgHarness [mg_fuzz_one]).  Section hypotheses: as
    Mg3/MgS3T's, TD_unlink_in weakened.  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF WalkDevKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgS5Sess MgS5Call MgGzLemmas
  MgWSess MgWWrite MgWFirst MgWClose MgWFail MgWFail2 MgWOpen MgWHok MgWFrame MgRFile MgRInv MgStdioF MgStdioR
  MgS3TD MgS3U MgS3C MgFsFacts MgKpFs MgRDecomp MgRLoad MgS3T.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.Mg3W Require Import MgS3CW MgS3UW.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section S3TW.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable T : TDOI.
Local Notation TDO := (tdo T).
Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Notation fb f := (fst (mf_ptr f)).
Local Notation wz := (Z_to_bv 64).
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.
Variable hblk : G -> list bptr.
Local Notation ob := (oblk hblk).
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis RT : forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
  Forall (fun o => bytes_ok (op_extra o) /\ 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH))
    ops ->
  fin_tail ops ->
  s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
  last codes Z_OK = Z_STREAM_END ->
  zlen (s5_fed ops) <= MG_MAXSIZE ->
  zlen outs <= 4294967290 /\ Forall (fun b => 0 <= b < 256) outs
  /\ fmagic outs /\ (outs <> [] -> r2_fit outs (s5_fed ops)) /\ (outs <> [] -> istep_fit outs)
  /\ (outs <> [] -> istep_prog outs).

Hypothesis TD_gzread : forall (F x : list Z) (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  zlen F <= 4294967290 -> fmagic F -> (F <> [] -> r2_fit F x) -> (F <> [] -> istep_fit F) -> (F <> [] -> istep_prog F) ->
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => ob (fst (fst r))) (fun _ _ => True).
Hypothesis TD_fread : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true ->
  TDO [] (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ => []) (fun _ _ => True).
Hypothesis TD_fwrite : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C bs : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true -> zlen bs <= 0x7ffff000 - FBUFSIZ ->
  TDO [] (fun s => s = s0) (mg_fwrite f bs) (fun _ => []) (fun _ _ => True).
Hypothesis TD_gzwrite : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => ob (fst r)) (fun _ _ => True).
Hypothesis TD_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDO [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).
Hypothesis TD_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDO [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Hypothesis TD_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDO [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
Hypothesis TD_fclose_w : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_fclose_r : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true -> mf_buf f = [] ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> rzok g ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Hypothesis TD_gzclose_w : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP iW lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Hypothesis TD_gzopen_r : forall (s0 : GSt), nolive s0 pOUT ->
  (forall e fs', open_target (gs_fs s0) pOUT 0 = Some (e, fs') ->
     exists i F, e = FdFile i (Z_to_bv 64 0) /\ fs_ino_data (gs_fs s0) i = gz_bytes F /\ zlen F < 2 ^ 62
                 /\ Forall (fun b => 0 <= b < 256) F) ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME [114; 98]) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Hypothesis TD_gzopen_w : forall (s0 : GSt) (k0 : word) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> nolive_but k0 s0 pOUT ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME mode) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Hypothesis TD_fopen_r : forall (s0 : GSt), nolive s0 pIN ->
  (forall e fs', open_target (gs_fs s0) pIN 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) false) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Hypothesis TD_fopen_w : forall (s0 : GSt) (k0 : word), nolive_but k0 s0 pIN ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) true) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
(** THE CHANGE: IN_NAME's unlink keeps names (some of those before), the bytes of a file still named, "/" and "/tmp";
    it need not remove IN_NAME. *)
Hypothesis TD_unlink_in : forall (s0 : GSt), nolive s0 pIN -> KpFs (gs_fs s0) ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ IN_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                  /\ fs_lookup (gs_fs s) root = fs_lookup (gs_fs s0) root
                  /\ fs_lookup (gs_fs s) tmp_dir = fs_lookup (gs_fs s0) tmp_dir).
Hypothesis TD_unlink_out : forall (s0 : GSt), nolive s0 pOUT ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ OUT_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)).

Local Notation TD_gzread_nilW := (TD_gzread_nil vsnprintf gfuel T hblk TD_gzread).

Theorem td_fuzz_one_nl_w : forall d : list Z, bytes_ok d ->
  TDO [] (fun s => nolive s pIN /\ nolive s pOUT /\ KpFs (gs_fs s)) (mg_fuzz_one gops gfuel strerror d) (fun _ => [])
      (fun r s => r = 0 /\ nolive s pIN).
Proof.
  intros d Hdb. apply TDO_point. intros s0 (Hni0 & Hno0 & HK0).
  unfold mg_fuzz_one.
  destruct ((zlen d <? 1) || (MG_MAXSIZE <? zlen d)) eqn:Esz; cbv iota.
  { apply TDO_ret. intros s ->. split; [reflexivity| exact Hni0]. }
  apply orb_false_iff in Esz as [Esz1 Esz2]. apply Z.ltb_ge in Esz1. apply Z.ltb_ge in Esz2.
  cbv zeta.
  set (fuel := S (S (Z.to_nat (zlen d)))).
  assert (Hfu : zlen d < Z.of_nat fuel) by (unfold fuel; rewrite !Nat2Z.inj_succ, Z2Nat.id by lia; lia).
  assert (HdL : zlen d < 2 ^ 62) by (unfold MG_MAXSIZE in Esz2; lia).
  destruct flw_facts_k as (Gw & Ga & Ge & Gm).
  (* fopen(IN_NAME, "wb") *)
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TD_fopen_w s0 (wz 0) (fun k e _ E => Hni0 k e E)) (mg_fopen_wf s0 (sealZ IN_NAME))). }
  intros o. cbv beta. apply TDO_point. intros s1 ((Hok1 & Herr1) & Hc1).
  destruct o as [f | er]; cbv iota.
  2:{ eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_perror; [vm_compute; reflexivity| apply SE]| apply mg_perror_keep]|].
      intros []. apply TDO_ret. intros s ->. split; [reflexivity|].
      intros k e E. rewrite (Herr1 er eq_refl k) in E. exact (Hni0 k e E). }
  destruct Hc1 as (e1 & Ht1 & Ge1 & Hwr1 & Hbuf1 & Hwf1 & Hfd1 & Hfree1 & Dq1).
  destruct (KpFs_open_in _ _ _ HK0 Ht1) as (HK1 & i & off1 & ->).
  pose proof (Hwf1 i off1 eq_refl) as Hw1.
  pose proof (Hok1 f eq_refl) as Hrg1.
  assert (Hro1 : open_target (gs_fs s1) pIN 0 = Some (FdFile i (wz 0), gs_fs s1))
    by exact (ot_wr_rd _ _ _ _ _ _ Gw Ga Ge Gm Ht1).
  (* fwrite(d) *)
  eapply TDO_bind.
  { apply TDO_call; [apply TDO_frame0; exact (TD_fwrite f s1 i [] d Hw1 Hrg1 ltac:(unfold MG_MAXSIZE, FBUFSIZ in *; lia))|].
    exact (mg_fwrite_wf s1 f i [] d Hw1 HdL). }
  intros [w f']. cbv beta iota. apply TDO_point. intros s2 (Ew & Hw2 & Efd2 & Ept2 & Fq2 & Dq2 & _).
  cbn [fst snd] in Ew, Hw2, Efd2, Ept2. subst w. rewrite Z.eqb_refl. cbv iota.
  eapply (TDO_bind T _ _ _ _ _ (fun (_ : unit) s => s = s2)); [apply TDO_ret; intros s Hs; exact Hs|]. intros [].
  (* fclose *)
  rewrite <- Ept2.
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TD_fclose_w f' s2 i ([] ++ d) Hw2 ltac:(rewrite Efd2; exact Hrg1))
             (mg_fclose_wf s2 f' i ([] ++ d) Hw2 ltac:(rewrite Efd2; exact Hfd1) HdL)). }
  intros r. cbv beta. apply TDO_point. intros s3 (-> & Fi3 & Fq3 & Dq3 & Hrm3).
  specialize (Hrm3 eq_refl). rewrite Efd2 in Dq3, Hrm3.
  rewrite Z.eqb_refl. cbv iota.
  eapply (TDO_bind T _ _ _ _ _ (fun (_ : unit) s => s = s3)); [apply TDO_ret; intros s Hs; exact Hs|]. intros [].
  assert (THRU : forall k e, k <> Z_to_bv 64 (mf_fd f) -> fd_lookup (gs_fds s3) k = Some e ->
                             fd_lookup (gs_fds s0) k = Some e).
  { intros k e Hk E. rewrite (Dq3 k Hk), (Dq2 k Hk), (Dq1 k Hk) in E. exact E. }
  assert (Hni3 : nolive s3 pIN).
  { intros k e E. destruct (bv_eqb k (Z_to_bv 64 (mf_fd f))) eqn:Ek.
    - apply bv_eqb_eq in Ek. subst k. rewrite Hrm3 in E. discriminate E.
    - apply bv_neq_of in Ek. exact (Hni0 k e (THRU k e Ek E)). }
  assert (Hno3 : nolive s3 pOUT).
  { intros k e E. destruct (bv_eqb k (Z_to_bv 64 (mf_fd f))) eqn:Ek.
    - apply bv_eqb_eq in Ek. subst k. rewrite Hrm3 in E. discriminate E.
    - apply bv_neq_of in Ek. exact (Hno0 k e (THRU k e Ek E)). }
  assert (Nm3 : forall q, fs_lookup (gs_fs s3) q = fs_lookup (gs_fs s1) q).
  { intros q. rewrite (proj1 Fq3 q). exact (proj1 Fq2 q). }
  assert (HK3 : KpFs (gs_fs s3)) by exact (KpFs_names _ _ Nm3 HK1).
  assert (Hr3 : open_target (gs_fs s3) pIN 0 = Some (FdFile i (wz 0), gs_fs s3)) by exact (ot_rd_ext _ _ _ _ Nm3 Hro1).
  (* file_compress(IN_NAME, mode) *)
  destruct (mg_outmode_ok (hd 0 d)) as (pm & Hpm & Hwm).
  eapply TDO_bind.
  { apply (TDO_pre T _ (FCpre d KpFs)).
    { intros s ->. split; [exists i; exact (conj Hr3 Fi3)| exact (conj Hni3 (conj Hno3 HK3))]. }
    exact (td_file_compress_w vsnprintf gfuel strerror T SE hblk FIN1 FIN2 TD_fread TD_gzwrite TD_error TD_fclose_r
             TD_gzclose_w d Hdb HdL Esz2 KpFs KpFs_sub Kp_open_mg TD_stderr TD_perror
             (fun s0 H _ HB => TD_fopen_r s0 H HB) (fun s0 k0 mode pm0 E0 W0 H _ => TD_gzopen_w s0 k0 mode pm0 E0 W0 H) TD_unlink_in
             fuel (mg_outmode (hd 0 d)) pm Hpm Hwm Hfu). }
  intros rc. apply TDO_point. intros s4 Hfc.
  destruct Hfc as [(-> & Hni4 & Hno4 & HK4 & (lv & st & x & Hlv & Hst & Hx & Hout4))
                  | (Hrc & Hi4 & Hni4 & HK4)].
  2:{ (* file_compress returned -1: return 0 *)
      replace (rc =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hrc). cbv iota.
      apply TDO_ret. intros s ->. split; [reflexivity| exact Hni4]. }
  rewrite Z.eqb_refl. cbv iota.
  (* file_uncompress(OUT_NAME) when file_compress returned 0; IN_NAME's binding now comes from its 0 result *)
  eapply (TDO_bind T _ _ _ _ (fun _ => []) (fun (ru : Z) s => ((ru = 0 /\ IU d s) \/ ru = -1) /\ nolive s pIN)).
  { - assert (Hwf4 : WFILE s4) by (intros e fs' H; exact (proj2 (KpFs_open_in _ _ _ HK4 H))).
      assert (Hxd : exists t, d = x ++ t) by (destruct Hx as [-> | ->]; [exists []; rewrite app_nil_r| exists d];
                                             reflexivity).
      assert (Hxf : zlen x < Z.of_nat fuel)
        by (destruct Hx as [-> | ->]; [exact Hfu| change (zlen (@nil Z)) with 0; lia]).
      destruct Hout4 as [Hon4 | (iO & Ho4 & Hss)].
      + (* OUT_NAME's read open binds nothing *)
        apply (TDO_pre T _ (FUW [])).
        { intros s ->. split; [right; exact Hon4|]. split; [exact Hwf4|]. split; [exact Hni4| exact Hno4]. }
        eapply TDO_mono.
        { exact (td_file_uncompress_w vsnprintf gfuel strerror T SE hblk TD_fwrite TD_error TD_stderr TD_perror TD_fclose_w
                   TD_gzclose_r [] [] (fun H => False_ind _ (H eq_refl)) (fun H => False_ind _ (H eq_refl))
                   (fun H => False_ind _ (H eq_refl)) ltac:(change (zlen (@nil Z)) with 0; lia) d (ex_intro _ d eq_refl)
                   TD_gzread_nilW TD_gzread_nilW TD_gzopen_r TD_fopen_w TD_unlink_out fuel
                   ltac:(change (zlen (@nil Z)) with 0; lia) ltac:(change (zlen (@nil Z)) with 0; lia) (Forall_nil _)). }
        intros r s H. exact H.
      + destruct Hss as [(Gj & ops & xe & u & codes & outs & Hrun & Hlast & Hops & Hft & Exf & Hout) | (Ex & Hout)].
        * (* OUT_NAME holds an ended session *)
          assert (Hxb : bytes_ok (s5_fed ops)) by (rewrite <- Exf; destruct Hx as [-> | ->]; [exact Hdb| constructor]).
          assert (Hxl : zlen (s5_fed ops) <= MG_MAXSIZE)
            by (rewrite <- Exf; destruct Hx as [-> | ->]; [lia| change (zlen (@nil Z)) with 0; unfold MG_MAXSIZE; lia]).
          destruct (RT Gj lv st ops xe u codes outs Hlv Hst (s5_ops_ok ops Hxb Hops) Hft Hrun Hlast Hxl)
            as (HoL & HoB & FM & R2 & IS2 & PG2).
          assert (HoL' : zlen outs < 2 ^ 62) by lia.
          rewrite Exf in Hxd, Hxf.
          apply (TDO_pre T _ (FUW outs)).
          { intros s ->. split; [left; exists iO; exact (conj Ho4 (Hout HoL'))|]. split; [exact Hwf4|].
            split; [exact Hni4| exact Hno4]. }
          eapply TDO_mono.
          { exact (td_file_uncompress_w vsnprintf gfuel strerror T SE hblk TD_fwrite TD_error TD_stderr TD_perror
                     TD_fclose_w TD_gzclose_r outs (s5_fed ops) FM R2 IS2 ltac:(unfold MG_MAXSIZE in Hxl; lia) d Hxd
                     (fun i g s0 fd off R => TD_gzread outs (s5_fed ops) i g s0 fd off R HoL FM R2 IS2 PG2)
                     TD_gzread_nilW TD_gzopen_r TD_fopen_w TD_unlink_out fuel Hxf HoL' HoB). }
          intros r s H. exact H.
        * (* OUT_NAME is empty *)
          subst x.
          apply (TDO_pre T _ (FUW [])).
          { intros s ->. split; [left; exists iO; exact (conj Ho4 Hout)|]. split; [exact Hwf4|].
            split; [exact Hni4| exact Hno4]. }
          eapply TDO_mono.
          { exact (td_file_uncompress_w vsnprintf gfuel strerror T SE hblk TD_fwrite TD_error TD_stderr TD_perror
                     TD_fclose_w TD_gzclose_r [] [] (fun H => False_ind _ (H eq_refl)) (fun H => False_ind _ (H eq_refl))
                     (fun H => False_ind _ (H eq_refl)) ltac:(change (zlen (@nil Z)) with 0; lia) d Hxd
                     TD_gzread_nilW TD_gzread_nilW TD_gzopen_r TD_fopen_w TD_unlink_out fuel Hxf
                     ltac:(change (zlen (@nil Z)) with 0; lia) (Forall_nil _)). }
          intros r s H. exact H. }
  intros ru. apply TDO_point. intros s5 (Hru & Hni5).
  destruct Hru as [(-> & Hiu5) | ->].
  2:{ (* file_uncompress returned -1: return 0 *)
      change (-1 =? 0) with false. cbv iota.
      apply TDO_ret. intros s ->. split; [reflexivity| exact Hni5]. }
  rewrite Z.eqb_refl. cbv iota.
  (* fopen(IN_NAME, "rb") and the read-back *)
  destruct Hiu5 as [Hnone | (iR & R & (t & ER) & HR & HdR)].
  - (* IN_NAME's read open binds nothing: the open fails *)
    eapply TDO_bind; [exact (tdo_sall T _ _ _ _ _ _ (TD_fopen_r s5 Hni5 ltac:(intros e fs' E; rewrite Hnone in E; discriminate E)) (mg_fopen_r_none s5 (sealZ IN_NAME) Hnone))|].
    intros o2. cbv beta. apply TDO_point. intros s6 ((_ & Herr6) & (e6 & Eo6)). subst o2. cbv iota.
    eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_perror; [vm_compute; reflexivity| apply SE]| apply mg_perror_keep]|].
    intros []. apply TDO_ret. intros s ->. split; [reflexivity|].
    intros k e E. rewrite (Herr6 e6 eq_refl k) in E. exact (Hni5 k e E).
  - (* IN_NAME holds R, a prefix of d *)
    assert (HRL : zlen R < 2 ^ 62) by (rewrite ER, zlen_app' in HdL; unfold zlen in *; lia).
    assert (HRB : Forall (fun b => 0 <= b < 256) R)
      by (unfold bytes_ok in Hdb; rewrite ER in Hdb; apply Forall_app in Hdb as [H _]; exact H).
    eapply TDO_bind.
    { exact (tdo_sall T _ _ _ _ _ _ (TD_fopen_r s5 Hni5 ltac:(intros e fs' E; rewrite HR in E; injection E as <- _; eexists; reflexivity))
               (mg_fopen_rf s5 (sealZ IN_NAME) iR R HR HdR HRL HRB)). }
    intros o2. cbv beta. apply TDO_point. intros s6 ((Hok6 & Herr6) & _ & Hc6).
    destruct o2 as [g | er2]; cbv iota.
    2:{ eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_perror; [vm_compute; reflexivity| apply SE]| apply mg_perror_keep]|].
        intros []. apply TDO_ret. intros s ->. split; [reflexivity|].
        intros k e E. rewrite (Herr6 er2 eq_refl k) in E. exact (Hni5 k e E). }
    destruct Hc6 as (Hrf6 & _ & Hfd6 & _ & Dq6).
    eapply TDO_bind.
    { apply (TDO_pre T _ (fun s => rfF s g iR R 0 /\ fd_rangeb (mf_fd g) = true /\ rq (mf_fd g) s6 s));
        [intros s ->; exact (conj Hrf6 (conj (Hok6 g eq_refl) (rq_refl _ _)))|].
      apply (td_check_loop_q T TD_fread); [exists t; exact ER|].
      rewrite ER, zlen_app' in Hfu. unfold zlen in *. lia. }
    intros g'. apply TDO_point. intros s7 (Hrf7 & Hrg7 & Efd7 & Hq7).
    assert (Hbuf7 : mf_buf g' = [])
      by (destruct Hrf7 as (_ & off & (_ & _ & Ho & _) & Hp & Eb & _); rewrite Eb; replace (off - zlen R) with 0 by lia;
          apply lsub_zero).
    assert (Hfd7 : 0 <= mf_fd g') by (rewrite Efd7; exact Hfd6).
    eapply TDO_bind;
      [exact (tdo_sall T _ _ _ _ _ _ (TD_fclose_r g' s7 iR R (zlen R) Hrf7 Hrg7 Hbuf7) (mg_fclose_rf s7 g' Hbuf7 Hfd7))|].
    intros r2. apply TDO_point. intros s8 (-> & _ & Dq8 & Hrm8).
    specialize (Hrm8 eq_refl). rewrite Efd7 in Dq8, Hrm8.
    eapply (TDO_bind T _ _ _ _ (fun _ => []) (fun (_ : unit) s => s = s8)).
    { rewrite Z.eqb_refl. apply TDO_ret. intros s Hs. exact Hs. }
    intros []. apply TDO_ret. intros s ->. split; [reflexivity|].
    intros k e E. destruct (bv_eqb k (Z_to_bv 64 (mf_fd g))) eqn:Ek.
    + apply bv_eqb_eq in Ek. subst k. rewrite Hrm8 in E. discriminate E.
    + apply bv_neq_of in Ek. rewrite (Dq8 k Ek), (proj2 Hq7 k Ek), (Dq6 k Ek) in E. exact (Hni5 k e E).
Qed.

End S3TW.
