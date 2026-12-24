(* LinExit: an extent loop's linear facts (xs_le: lin <= lin over the integers) as ordinary conditions.
   A one-atom lin ([n], c) is the sv SOff n c, and ([], c) is SLit c, when its value lies in [0, 2^64 - 1]
   (checked by ExtLin.lin_le against the facts and the linear facts themselves).  Each fact a <= b gives a GEU
   condition in three forms: as is, and with either side's constant moved across (so that p + 9 <= end also gives
   p <= end - 9, which needs no range for p).  push_conds adds them to the facts; st_okF_push lifts st_okF. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov ExtLin LinFM LinCov.
Import ListNotations.
Open Scope Z_scope.

Definition lsv (l : lin) : option sv :=
match l with ([n], c) => Some (SOff n c) | ([], c) => Some (SLit c) | _ => None end.
Lemma lsv_U : forall E l v, lsv l = Some v -> 0 <= lden E l <= M64m1 -> U E v = lden E l.
Proof.
intros E [[|n [|m t]] c] v H R; cbn in H; try discriminate; injection H as <-; unfold lden in *; cbn [fst snd asum] in *.
- rewrite U_SLit. apply zcanon_small'. lia.
- rewrite U_SOff. unfold uat in *. rewrite zcanon_small' by lia. lia.
Qed.
Definition lok (G : facts) (F : list (lin * lin)) (l : lin) : bool := lin_le G F ([], 0) l && lin_le G F l ([], M64m1).
Lemma lok_sound : forall E G F l, facts_ok E G -> lfacts_ok E F -> lok G F l = true -> 0 <= lden E l <= M64m1.
Proof.
intros E G F l HG HF H. unfold lok in H. apply andb_prop in H as [H1 H2].
pose proof (lin_le_sound E G F _ _ HG HF H1). pose proof (lin_le_sound E G F _ _ HG HF H2).
unfold lden in *. cbn [fst snd asum] in *. lia.
Qed.
Definition lshift (l : lin) (d : Z) : lin := (fst l, snd l + d).
Lemma lden_shift : forall E l d, lden E (lshift l d) = lden E l + d.
Proof. intros E [a c] d. unfold lden, lshift. cbn [fst snd]. lia. Qed.
Definition xcond1 (G : facts) (F : list (lin * lin)) (a b : lin) : list acond :=
  flat_map (fun p => match lsv (fst p), lsv (snd p) with
                     | Some x, Some y => if lok G F (fst p) && lok G F (snd p) then [mkAC BC_GEU y x] else []
                     | _, _ => [] end)
    [(a, b); (lshift a (- snd a), lshift b (- snd a)); (lshift a (- snd b), lshift b (- snd b))].
Definition xconds (G : facts) (F : list (lin * lin)) : list acond := flat_map (fun p => xcond1 G F (fst p) (snd p)) F.

Lemma xcond1_ok : forall E G F a b, facts_ok E G -> lfacts_ok E F -> lden E a <= lden E b ->
  Forall (acond_ok E) (xcond1 G F a b).
Proof.
intros E G F a b HG HF Hab. unfold xcond1. rewrite Forall_forall. intros c Hc.
apply in_flat_map in Hc as (p & Hp & Hc).
assert (Hle : lden E (fst p) <= lden E (snd p)).
{ cbn in Hp. destruct Hp as [<-|[<-|[<-|[]]]]; cbn [fst snd]; rewrite ?lden_shift; lia. }
destruct (lsv (fst p)) as [x|] eqn:Hx; [|contradiction]. destruct (lsv (snd p)) as [y|] eqn:Hy; [|contradiction].
destruct (lok G F (fst p) && lok G F (snd p)) eqn:Hk; [|contradiction]. apply andb_prop in Hk as [K1 K2].
destruct Hc as [<-|[]]. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken]. apply negb_true_iff.
rewrite bv_ltu_unsigned. apply Z.ltb_ge. change (bv_unsigned (sv_denot E y)) with (U E y).
change (bv_unsigned (sv_denot E x)) with (U E x).
rewrite (lsv_U E _ x Hx (lok_sound E G F _ HG HF K1)), (lsv_U E _ y Hy (lok_sound E G F _ HG HF K2)). exact Hle.
Qed.
Lemma xconds_ok : forall E G F, facts_ok E G -> lfacts_ok E F -> Forall (acond_ok E) (xconds G F).
Proof.
intros E G F HG HF. unfold xconds. rewrite Forall_forall. intros c Hc. apply in_flat_map in Hc as (p & Hp & Hc).
unfold lfacts_ok in HF. pose proof (proj1 (Forall_forall _ _) HF p Hp) as Hle.
exact (proj1 (Forall_forall _ _) (xcond1_ok E G F _ _ HG HF Hle) c Hc).
Qed.

Definition push_facts (G : facts) (l : list acond) : facts := mkFacts (f_atoms G) (l ++ f_conds G) (f_alias G).
Definition push_conds (ss : sstate) (l : list acond) : sstate := with_facts ss (push_facts (ss_facts ss) l).
Lemma conds_ok_app : forall E l m, Forall (acond_ok E) l -> conds_ok E m -> conds_ok E (l ++ m).
Proof. intros E l m H Hm. induction H as [|c l Hc Hl IH]; cbn; [exact Hm | exact (conj Hc IH)]. Qed.
Lemma push_facts_ok : forall E G l, facts_ok E G -> Forall (acond_ok E) l -> facts_ok E (push_facts G l).
Proof. intros E G l (HA & HC & HL) Hl. exact (conj HA (conj (conds_ok_app E l _ Hl HC) HL)). Qed.
Lemma st_okF_push {fx : FPState} : forall segs E ss ms l, st_okF segs E ss ms -> Forall (acond_ok E) l ->
  st_okF segs E (push_conds ss l) ms.
Proof.
intros segs E ss ms l HS Hl. apply st_okF_with_facts; [exact HS|]. apply push_facts_ok; [|exact Hl].
exact (st_okF_facts segs E ss ms HS).
Qed.
Print Assumptions st_okF_push.
Print Assumptions xconds_ok.
