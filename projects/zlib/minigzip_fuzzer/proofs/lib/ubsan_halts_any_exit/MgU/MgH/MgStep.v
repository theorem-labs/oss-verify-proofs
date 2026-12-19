(** * MgH.MgStep — minigzip S2 (       ): small stepping facts the harness walks share.
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)

    - [ileave]: from the stepper's [evt] back to [implM] at a call;
    - [mg_signed64]: a signed 64-bit literal;
    - [implM_insert]: a pure model step ([mret a]) put in front, to meet a call whose model is [gret] (gzerror);
    - [rdn_relro] / [got_stderr_read] / [stderr_var_read]: the harness reads stderr through the GOT slot 0x2f740
      (holding 0x2f6f0, musl's [stderr]) and then that variable (holding 0x307e8); both lie in RELRO, which the env
      keeps clean ([relro_clean]: no byte written), so the loads read the image. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Tac Ceiling ITree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Lemma mg_signed64 : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> bv_signed (Z_to_bv 64 v) = v.
Proof.
  intros v Hv. rewrite Z_to_bv_signed. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 64) with (2 ^ 63). change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. lia.
Qed.

(** A signed C value tested against 0 through its 64-bit pattern. *)
Lemma bv_eqb_wz0 : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> bv_eqb (Z_to_bv 64 v) (Z_to_bv 64 0) = (v =? 0).
Proof.
  intros v Hv. destruct (Z.eqb_spec v 0) as [->|Hne]; [reflexivity|].
  unfold bv_eqb. apply Z.eqb_neq. rewrite !unsigned_lit_wrap. change (0 mod 2 ^ 64) with 0.
  intros E. apply Hne. destruct (Z.leb_spec 0 v) as [Hp|Hn].
  - rewrite Z.mod_small in E by lia. exact E.
  - assert (E2 : (v + 2 ^ 64) mod 2 ^ 64 = 0).
    { rewrite <- (Z.mod_add (v + 2 ^ 64) (-1) (2 ^ 64)) by lia. replace (v + 2 ^ 64 + -1 * 2 ^ 64) with v by lia.
      exact E. }
    rewrite Z.mod_small in E2 by lia. lia.
Qed.

Section PostEvt.
Context {node : Type}.
Variable at_node : node -> machine_state -> Prop.
Lemma impl_post_evt : forall {R} (t : itree node R) (Q : R -> machine_state -> Prop) ms,
  impl usegs at_node t (fun r ms' => evt usegs (Q r) ms') ms -> impl usegs at_node t Q ms.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros Q ms H; cbn in *.
  - destruct H as (ms1 & S1 & ms2 & S2 & HQ). exists ms2. split; [eapply msteps_trans; eauto| exact HQ].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
  - destruct H as [bs H]. exists bs. apply IH. exact H.
Qed.
End PostEvt.

Section Insert.
Context {St : Type}.
Lemma implM_insert : forall {A B} (a : A) (c : @M St B) s Q ms,
  implM usegs (mbind (mret a) (fun _ => c)) s Q ms -> implM usegs c s Q ms.
Proof. intros A B a c s Q ms H. exact H. Qed.

(** A post the machine reaches after the model returns (an epilogue after a terminal call). *)
Lemma implM_post_evt : forall {A} (c : @M St A) s (Q : A -> St -> machine_state -> Prop) ms,
  implM usegs c s (fun a s' ms' => evt usegs (Q a s') ms') ms -> implM usegs c s Q ms.
Proof.
  intros A c s Q ms H. unfold implM in *. apply impl_post_evt.
  eapply impl_mono; [exact H|]. intros [|[a s']] ms' H'; cbn in *; [apply evt_done; exact I| exact H'].
Qed.

(** A model step that is [munr] refines anything. *)
Lemma implM_munr_bind : forall {A B} (k : A -> @M St B) s Q ms, implM usegs (mbind munr k) s Q ms.
Proof.
  intros A B k s Q ms. apply (implM_bind usegs munr k s (fun _ _ _ => False)); [apply implM_unr| intros; contradiction].
Qed.
End Insert.

Lemma rdn_relro : forall m n A, relro_clean m -> RELRO_LO <= A -> A + Z.of_nat n <= RELRO_HI ->
  rdn usegs m (wa A) n = rdn usegs (fun _ => None) (wa A) n.
Proof.
  intros m n. induction n as [|n IH]; intros A H H1 H2; [reflexivity|].
  cbn [rdn]. unfold RELRO_LO, RELRO_HI in *.
  rewrite (H (wa A)) by (rewrite wa_unsigned by lia; unfold RELRO_LO, RELRO_HI; lia).
  rewrite wa_succ. rewrite (IH (A + 1) H) by (unfold RELRO_LO, RELRO_HI; lia). reflexivity.
Qed.

Lemma got_stderr_read : forall m, relro_clean m ->
  ov_read_bytes usegs m (wa (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z)) 8 = Some (map (Z_to_bv 8) [(symaddr (Symbols.Ubsan.s_stderr mod 256)%Z); (symaddr (Symbols.Ubsan.s_stderr / 256 mod 256)%Z); (symaddr (Symbols.Ubsan.s_stderr / 65536 mod 256)%Z); 0; 0; 0; 0; 0]).  (* the bytes of stderr's address *)
Proof.
  intros m H. rewrite ov_rdn, (rdn_relro m 8 (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z) H) by (unfold RELRO_LO, RELRO_HI; lia).
  vm_compute. reflexivity.
Qed.

Lemma stderr_var_read : forall m, relro_clean m ->
  ov_read_bytes usegs m (wa (symaddr Symbols.Ubsan.s_stderr)) 8 = Some (map (Z_to_bv 8) [(symaddr (Symbols.Ubsan.s___stderr_FILE mod 256)%Z); (symaddr (Symbols.Ubsan.s___stderr_FILE / 256 mod 256)%Z); (symaddr (Symbols.Ubsan.s___stderr_FILE / 65536 mod 256)%Z); 0; 0; 0; 0; 0]).  (* the bytes of __stderr_FILE's address *)
Proof.
  intros m H. rewrite ov_rdn, (rdn_relro m 8 (symaddr Symbols.Ubsan.s_stderr) H) by (unfold RELRO_LO, RELRO_HI; lia).
  vm_compute. reflexivity.
Qed.

Section Env.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma genvW_relro : forall c s m O sp tp lo, genvW c s m O sp tp lo -> relro_clean m.
Proof. intros c s m O sp tp lo H. apply genvW_genv in H. destruct H as [(_ & R & _) _]. exact R. Qed.
End Env.
