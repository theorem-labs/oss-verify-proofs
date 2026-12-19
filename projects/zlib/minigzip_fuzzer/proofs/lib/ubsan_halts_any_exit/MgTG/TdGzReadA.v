(** * MgTG.TdGzReadA —         (minigzip (b), 2026-11-03): TD_gzread's bottom layer, at        's [MgT.TdW.tdoW]

    The read side's file actions, each defined on        's read state ([MgRFile.rfile]) and keeping the handle's
    blocks:
    - [td_c_read]: one read through a read fd (TdGzKit's [g_sys_readW_spec]);
    - [td_gz_load_loop]: gz_load's loop, fuel above the bytes still wanted (each read either ends at end of file or
      delivers a byte);
    - [td_gz_avail]: gz_avail, with room left in [in].
    The values come from        's SALL facts ([MgRFile.c_read_rfile]) through [tdoW_sall]. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApi MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgGzLemmas MgRFile MgRLoad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzKit TdGzWrite.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** A SALL fact at one state of its invariant. *)
Lemma SALL_at_eq : forall {A} (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop) (s1 : GSt),
  SALL Inv m P -> Inv s1 -> SALL (fun s => s = s1) m P.
Proof. intros A Inv m P s1 H H1. apply (SALL_pre Inv); [intros s ->; exact H1| exact H]. Qed.

Section ReadA.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).

(** One read through a read fd, at [GR]. *)
Lemma td_c_read : forall (O : list bptr) (s0 : GSt) (fd n : Z) (p : Fs.ino) (F : list Z) (off : Z),
  rfile s0 fd p F off -> fd_rangeb fd = true -> 0 < n <= 0x7ffff000 ->
  tdoW O (fun s => s = s0) (c_read gops fd n) (fun _ => O) (fun _ _ => True).
Proof.
  intros O s0 fd n p F off (Gf & Fp & _) Hfd Hn X.
  assert (Hrd : rd_fileb s0 fd = true) by (unfold rd_fileb; rewrite Gf; reflexivity).
  unfold c_read. cbn [gsys_read gbind gret gzopsMg].
  apply mspec_pointwise. intros s1 mo1 [-> HG].
  eapply mspec_bind; [eapply mspec_pre; [apply (g_sys_readW_spec (O ++ X) fd n s0 Hfd Hn Hrd)|]|].
  { intros s mo [-> ->]. split; [reflexivity| exact HG]. }
  intros [r bs]. apply mspec_ret. intros s mo [HG' _]. split; [exact I| exact HG'].
Qed.

(** gz_load's loop on a read fd, fuel above the bytes still wanted. It answers 0, and it ends at end of file (the
    eof flag set) or with all [len] bytes. *)
Lemma td_gz_load_loop : forall (n : nat) (g : G) (len : Z) (acc : list Z) (O : list bptr) (s0 : GSt) (fd : Z)
    (p : Fs.ino) (F : list Z) (off : Z),
  rfile s0 fd p F off -> g_fd g = fd -> fd_rangeb fd = true -> zlen acc < len -> len - zlen acc < Z.of_nat n ->
  tdoW O (fun s => s = s0) (gz_load_loop gops n g len acc) (fun _ => O)
       (fun r _ => hb (fst (fst r)) = hb g /\ snd r = 0
                   /\ (g_eof (fst (fst r)) <> 0 \/ len <= zlen (snd (fst r)))).
Proof.
  induction n as [|n IH]; intros g len acc O s0 fd p F off Hr Hfd Hrg Hl Hfu.
  { cbn [Z.of_nat] in Hfu. lia. }
  pose proof Hr as (_ & _ & Ho & _).
  cbn [gz_load_loop]. cbv zeta. cbn [gbind gret gzopsMg]. rewrite Hfd.
  set (get := Z.min (len - zlen acc) GZ_MAXPUT).
  assert (Hget : 0 < get <= 0x7ffff000) by (unfold get, GZ_MAXPUT; lia).
  eapply tdoW_bind.
  { exact (tdoW_sall O _ _ _ _ _ (td_c_read O s0 fd get p F off Hr Hrg Hget)
             (c_read_rfile vsnprintf s0 fd get p F off Hr Hrg Hget)). }
  intros r. apply tdoW_pointwise. intros s1 (_ & Er & Hr1 & _). subst r. cbv iota.
  assert (Ebs : zlen (lsub F off get) = Z.min get (zlen F - off)) by (apply lsub_zlen_min; lia).
  destruct (zlen (lsub F off get)) as [|k|k] eqn:Ek; cbv iota zeta.
  - cbn [gret gzopsMg]. apply tdoW_ret. intros _ _. cbn [fst snd].
    split; [rewrite !hblk_eq; reflexivity| split; [reflexivity| left; cbn [g_eof set_eof]; lia]].
  - rewrite firstn_all2 by (unfold zlen in Ek; lia).
    destruct (zlen (acc ++ lsub F off get) <? len) eqn:Elt; cbv iota.
    + apply Z.ltb_lt in Elt.
      eapply tdoW_conseq;
        [| exact (IH g len (acc ++ lsub F off get) O s1 fd p F (off + Z.pos k) Hr1 Hfd Hrg Elt
                    ltac:(rewrite zlen_app', Ek; rewrite Nat2Z.inj_succ in Hfu; lia)) |];
        [intros s' Hs'; exact Hs' | intros a s' Ha; exact Ha].
    + cbn [gret gzopsMg]. apply tdoW_ret. intros _ _. cbn [fst snd].
      split; [reflexivity| split; [reflexivity| right; apply Z.ltb_ge in Elt; exact Elt]].
  - lia.
Qed.

(** gz_avail with room in [in], on a read fd. When it answers 0 with nothing in [in], the eof flag is set. *)
Lemma td_gz_avail_e : forall (g : G) (O : list bptr) (s0 : GSt) (fd : Z) (p : Fs.ino) (F : list Z) (off : Z),
  rfile s0 fd p F off -> g_fd g = fd -> fd_rangeb fd = true -> 0 <= s_ain (g_strm g) < g_size g ->
  g_size g <= 2 ^ 30 -> 2 ^ 31 <= Z.of_nat gfuel ->
  tdoW O (fun s => s = s0) (gz_avail gops gfuel g) (fun _ => O)
       (fun r _ => hb (fst r) = hb g /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0 -> g_eof (fst r) <> 0)).
Proof.
  intros g O s0 fd p F off Hr Hfd Hrg Ha Hsz Hgf.
  unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))).
  { cbn [gret gzopsMg]. apply tdoW_ret. intros _ _. split; [reflexivity|]. intros E. cbn [snd] in E. discriminate E. }
  destruct (negb (g_eof g =? 0)) eqn:Ee.
  { cbn [gret gzopsMg]. apply tdoW_ret. intros _ _. split; [reflexivity|]. intros _ _ E. cbn [fst] in E.
    rewrite E in Ee. cbn in Ee. discriminate Ee. }
  cbv zeta. cbn [gbind gret gzopsMg].
  set (g1 := if negb (s_ain (g_strm g) =? 0) then set_inb (lput (b_data (g_in g)) 0 (in_avail g)) g else g).
  assert (Hk1 : hb g1 = hb g) by (unfold g1; destruct (negb (s_ain (g_strm g) =? 0)); rewrite !hblk_eq; reflexivity).
  assert (Hs1 : g_size g1 = g_size g) by (unfold g1; destruct (negb (s_ain (g_strm g) =? 0)); reflexivity).
  assert (Hf1 : g_fd g1 = fd) by (unfold g1; destruct (negb (s_ain (g_strm g) =? 0)); exact Hfd).
  unfold gz_load.
  eapply tdoW_bind.
  { (* zlib 1.4 (s2): gz_load first clears [again] *)
    apply (td_gz_load_loop gfuel (set_again 0 g1) (g_size g1 - s_ain (g_strm g)) [] O s0 fd p F off Hr Hf1 Hrg).
    - change (zlen (@nil Z)) with 0. lia.
    - change (zlen (@nil Z)) with 0. lia. }
  intros [[g2 got] r]. cbv beta iota. intros X.
  apply mspec_pointwise. intros s2 mo2 [(Hk2 & Er & Heo) HG]. cbn [fst snd] in Hk2, Er, Heo. subst r.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  apply mspec_ret. intros s mo [-> ->]. split; [| exact HG]. cbn [fst]. split.
  - rewrite <- Hk1. transitivity (hb (set_again 0 g1)); [| rewrite !hblk_eq; reflexivity].
    rewrite <- Hk2. rewrite !hblk_eq. reflexivity.
  - intros _ E. cbn [set_src set_ain set_inb set_in GzDefs.set_strm g_strm s_ain g_eof] in E |- *.
    destruct Heo as [Heo|Heo]; [exact Heo|]. exfalso.
    assert (0 <= zlen got) by (unfold zlen; lia). lia.
Qed.

Lemma td_gz_avail : forall (g : G) (O : list bptr) (s0 : GSt) (fd : Z) (p : Fs.ino) (F : list Z) (off : Z),
  rfile s0 fd p F off -> g_fd g = fd -> fd_rangeb fd = true -> 0 <= s_ain (g_strm g) < g_size g ->
  g_size g <= 2 ^ 30 -> 2 ^ 31 <= Z.of_nat gfuel ->
  tdoW O (fun s => s = s0) (gz_avail gops gfuel g) (fun _ => O) (fun r _ => hb (fst r) = hb g).
Proof.
  intros g O s0 fd p F off Hr Hfd Hrg Ha Hsz Hgf.
  eapply tdoW_conseq; [intros s Hs; exact Hs| exact (td_gz_avail_e g O s0 fd p F off Hr Hfd Hrg Ha Hsz Hgf)|].
  intros a s [H _]. exact H.
Qed.

End ReadA.
