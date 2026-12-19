(** * Mg3.MgWFail2 — gzclose on a write handle with no buffers (fresh, or after a failed gz_init) (       , minigzip
      S3, 2026-11-03)

    [gzclose_fresh]: gz_comp(Z_FINISH) runs gz_init again (MgWFail's [gz_init_any]).  If it allocates, the handle is a
    session fed nothing, and gzclose ends it (MgWClose's [comp_fin] and gzclose_w's tail): the file holds an ended
    session's output (an empty gzip member).  If it fails, nothing is written: the file stays empty. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzWrite GzModelE GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgS5Sess MgS5Call MgGzLemmas MgWSess
  MgWWrite MgWInit MgWFirst MgWClose MgWFail.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section WFail2.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
(* #2049 (       m12): the .gz file is named by its inode (MgWFile m3); its bytes are the inode's *)
Variable p : Fs.ino.

(** Mg3/MgWClose's session-form Z_FINISH facts (       , B6). *)
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.

Theorem gzclose_fresh : forall (h : G) (s0 : GSt),
  wfresh_any p h s0 -> 0 <= lv_of (g_level h) <= 9 ->
  SALL (fun s => s = s0) (gzclose gops gfuel (Some h))
    (fun r s' => fst r = None
       /\ ((exists (Gj : N -> Z -> Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
              s5_run (dinitG2_of Gj cs0 (lv_of (g_level h)) (g_strategy h)) [] ops = (xe, u, codes, outs)
              /\ last codes Z_OK = Z_STREAM_END
              /\ Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops
              /\ fin_tail ops
              /\ [] = s5_fed ops
              /\ (zlen outs < 2 ^ 62 -> fs_ino_data (gs_fs s') p = gz_bytes outs))
           \/ fs_ino_data (gs_fs s') p = gz_bytes [])).
Proof.
  intros h s0 Hf Hlvr.
  (* zlib 1.4 (s2): wfresh_any's sixth conjunct is [g_skip h = 0] (gzclose_w tests skip) and it ends with
     [g_again h = 0] *)
  pose proof Hf as (Hsz & Hwant & Hm1 & Hd & Hr & Hk & Hain & Hoff & Hio & Hfd & Hwf & Hst & Hag0).
  unfold gzclose. replace (g_mode h =? GZ_READ) with false by (rewrite Hm1; reflexivity). cbv iota.
  unfold gzclose_w. replace (negb (g_mode h =? GZ_WRITE)) with false by (rewrite Hm1; reflexivity). cbv iota.
  cbn [gbind gret gr_opsMg gzopsMg].
  unfold gz_seek_pending. rewrite Hk. cbn [negb Z.eqb].
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (h, 0) /\ s = s0).
  { apply SALL_ret. intros s ->. split; reflexivity. }
  intros [g1 r1] s [E ->]. injection E as -> ->. cbv beta iota zeta.
  set (x0 := fun Gj => dinitG2_of Gj cs0 (lv_of (g_level h)) (g_strategy h)).
  eapply (SALL_bind (fun s' => s' = s0)) with
    (Q := fun r s' => (snd r = 0 /\ exists Gj, wsessE p (x0 Gj) (fst r) s' [] /\ g_size (fst r) <> 0
                                              /\ g_direct (fst r) = 0)
                      \/ (snd r = -1 /\ g_size (fst r) = 0 /\ gq s0 s')); [| | reflexivity].
  { (* gz_comp(Z_FINISH): gz_init, then the deflate loop *)
    unfold gz_comp. rewrite Hsz. cbn [Z.eqb]. cbv iota. cbn [gbind gret gr_opsMg gzopsMg].
    eapply SALL_bind; [exact (gz_init_any vsnprintf p h s0 Hf)|].
    intros [g0 r0] s1 (Hq & [(E0 & Gj & Hs0 & Em0 & Ed0 & Er0 & Ek0)| (E0 & K0)]); cbn [fst snd] in *; subst r0.
    - assert (HX0 : exists (Gj' : N -> Z -> Z) (lv st : Z),
                0 <= lv <= 9 /\ 0 <= st <= Z_FIXED /\ x0 Gj = dinitG2_of Gj' cs0 lv st)
        by (exists Gj, (lv_of (g_level h)), (g_strategy h); split; [exact Hlvr|]; split; [exact Hst| reflexivity]).
      pose proof (comp_fin vsnprintf gfuel p (x0 Gj) FIN1 FIN2 HX0 g0 s1 [] (Forall_nil _)
                    ltac:(unfold zlen; cbn; lia) Hs0 Ed0 Er0) as H.
      pose proof Hs0 as (d & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((Hsz0 & _) & _) & _).
      unfold gz_comp in H. replace (g_size g0 =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
      cbn [gbind gret gr_opsMg gzopsMg] in H.
      cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply all_ret_mono; [| exact (H s1 eq_refl)].
      intros [|[[g2 r2] s2]]; cbn [okS]; [intros; exact I|]. intros (E1 & E2 & E3 & E4 & E5 & E6 & E7).
      cbn [fst snd] in *. left. split; [exact E1|]. exists Gj. split; [exact E2|]. split; [rewrite E4; lia|].
      rewrite E5. exact Ed0.
    - cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota. unfold mret. cbn [all_ret okS fst snd].
      right. split; [reflexivity|]. destruct K0 as (K1 & _). split; [rewrite K1; exact Hsz| exact Hq]. }
  intros [g2 r2] s [Hc | (E2 & Esz2 & Hq)]; cbn [fst snd] in *.
  - (* the session ended: gzclose_w's tail, as in MgWClose.gzclose_ok *)
    destruct Hc as (E1 & Gj & HE & Esz & Edir). subst r2. cbv beta iota zeta.
    destruct HE as (d & ops & u & codes & outs & Ez & Erun & Hq & Hlast & Hops & Hft & Efed & Eav & Hsh & Hw & Hfile).
    set (Fin := fun s' : GSt => fs_ino_data (gs_fs s') p = gz_bytes outs).
    apply (SALL_at (fun s' => gq s s' /\ (zlen outs < 2 ^ 62 -> Fin s'))).
    { split; [apply gq_refl|]. intros Hlt. pose proof (Hfile Hlt) as (_ & F & _). exact F. }
    replace (negb (g_size g2 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Esz).
    rewrite Edir. cbv iota. rewrite Ez. cbv iota.
    assert (KEEP : forall (A : Type) (m : @M GSt A), SALL (gq s) m (fun _ => gq s) ->
              SALL (fun s' => gq s s' /\ (zlen outs < 2 ^ 62 -> Fin s')) m
                   (fun _ s' => gq s s' /\ (zlen outs < 2 ^ 62 -> Fin s'))).
    { intros A m H s' [Hq' Hf']. eapply all_ret_mono; [| exact (H s' Hq')].
      intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros Hq''. split; [exact Hq''|].
      intros Hlt. specialize (Hf' Hlt). unfold Fin in *. destruct Hq' as [_ F1]. destruct Hq'' as [_ F2].
      rewrite F2, <- F1. exact Hf'. }
    eapply SALL_bind.
    { apply KEEP.
      eapply SALL_bind with (Q := fun _ => gq s); [| intros []; apply g_free_gq].
      eapply SALL_bind with (Q := fun _ => gq s); [| intros []; apply g_free_gq].
      eapply SALL_bind with (Q := fun _ => gq s); [apply gd_end_gq| intros _; apply ret_gq]. }
    intros [].
    eapply SALL_bind with (Q := fun g3 s' => (gq s s' /\ (zlen outs < 2 ^ 62 -> Fin s')) /\ g_fd g3 = g_fd g2).
    { intros s' [Hq' Hf']. eapply all_ret_mono; [| exact (gz_error_ok_gq vsnprintf s g2 s' Hq')].
      intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros (Hq'' & E3 & _ & _). split; [| exact E3].
      split; [exact Hq''|]. intros Hlt. specialize (Hf' Hlt). unfold Fin in *. destruct Hq' as [_ F1].
      destruct Hq'' as [_ F2]. rewrite F2, <- F1. exact Hf'. }
    intros g3. apply SALL_hypC. intros _.
    eapply SALL_bind; [apply KEEP; apply g_free_gq|]. intros [].
    eapply SALL_bind with (Q := fun _ s' => zlen outs < 2 ^ 62 -> Fin s').
    { intros s' [Hq' Hf']. eapply all_ret_mono; [| exact (c_close_fs vsnprintf (gs_fs s') (g_fd g3) s' eq_refl)].
      intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros E Hlt. unfold Fin. rewrite E. exact (Hf' Hlt). }
    intros rc. eapply SALL_bind with (Q := fun _ s' => zlen outs < 2 ^ 62 -> Fin s').
    { intros s' Hf'. eapply all_ret_mono; [| exact (g_free_gq s' (Some (g_self g3)) s' (gq_refl s'))].
      intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros [_ E] Hlt. unfold Fin in *. rewrite E. exact (Hf' Hlt). }
    intros []. apply SALL_ret. intros s' Hf'. split; [reflexivity|]. left.
    exists Gj, ops, (dd_x d), u, codes, outs. split; [exact Erun|]. split; [exact Hlast|]. split; [exact Hops|]. split; [exact Hft|].
    split; [exact Efed| exact Hf'].
  - (* gz_init failed again: nothing written *)
    subst r2. cbv beta iota zeta.
    apply (SALL_at (fun s' => gq s0 s')); [exact Hq|].
    rewrite Esz2. cbn [negb Z.eqb]. cbv iota.
    eapply SALL_bind with (Q := fun _ => gq s0); [apply ret_gq|]. intros [].
    eapply SALL_bind with (Q := fun g3 s' => gq s0 s'); [eapply SALL_mono; [apply gz_error_ok_gq| intros a s' H; exact (proj1 H)]|].
    intros g3. eapply SALL_bind; [apply g_free_gq|]. intros [].
    eapply SALL_bind with (Q := fun _ s' => gs_fs s' = gs_fs s0).
    { intros s' Hq'. eapply all_ret_mono; [| exact (c_close_fs vsnprintf (gs_fs s') (g_fd g3) s' eq_refl)].
      intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros E. rewrite E. exact (proj2 Hq'). }
    intros rc. eapply SALL_bind with (Q := fun _ s' => gs_fs s' = gs_fs s0).
    { intros s' Hf'. eapply all_ret_mono; [| exact (g_free_gq s' (Some (g_self g3)) s' (gq_refl s'))].
      intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros [_ E]. rewrite E. exact Hf'. }
    intros []. apply SALL_ret. intros s' Hf'. split; [reflexivity|]. right.
    destruct Hwf as (_ & F & _). rewrite Hf'. exact F.
Qed.

End WFail2.
