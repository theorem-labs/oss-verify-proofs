
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzU.UGzLibP — U4, on the UBSan image ([usegs]), ported from GzP.GzLibP — gz_error's contract on gzio_fuzzer's image (c1)

    gz_error (gzlib.c, at 0x17648): the old message freed (unless the old error was Z_MEM_ERROR), x.have
    cleared for a fatal error, the error stored, and for a message other than Z_MEM_ERROR's, "path: msg"
    allocated with malloc(strlen(path) + strlen(msg) + 3) and written by a tail call of
    snprintf(new, n, "%s%s%s", path, ": ", msg).

    The callees by their statements: [GzCallees.malloc_spec] / [free_spec], and two assumed here as
    section hypotheses, for the instance to discharge:
    - [strlen_cspec]: strlen of a C string that an owned allocation or read-only memory holds;
    - [snprintf3_cspec]: snprintf(buf, n, "%s%s%s", s1, s2, s3) into an owned block of [n] bytes.
    The caller's world by [GzEnvLaws.env_laws].
    [gz_error_ok2] proves [GzContracts.gz_error_stmt2]; [gz_error_ok] the weaker [gz_error_stmt] from it. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** "%s%s%s", as gz_error passes it to snprintf. *)
Definition fmt_sss : list Z := [37; 115; 37; 115; 37; 115].

(** A stack pointer lowered by [k] (the stepper's form). *)
Lemma ge_sp_minus : forall (sp : word) k, - bv_unsigned sp <= k <= 0 ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = bv_unsigned sp + k.
Proof.
  intros sp k Hk. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  rewrite unsigned_lit_wrap. rewrite Z.mod_small; lia.
Qed.

Lemma disj_all_cons2 : forall a b W K, disj_all [(a, b)] K -> disj_all W K -> disj_all ((a, b) :: W) K.
Proof.
  intros a b W K H1 H2. unfold disj_all in *. rewrite Forall_forall in *. intros iv Hiv.
  specialize (H1 iv Hiv). specialize (H2 iv Hiv). cbn [disjoint_from] in *. tauto.
Qed.

Section GzErr.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

(** Where a C string lives: inside an allocation the gz layer owns (its NUL too), in read-only memory,
    or in the caller's frame, above the callee's stack pointer [sp].  (strlen reads the aligned word
    holding the NUL; the instance shows that word readable.) *)
Definition str_home (sp : word) (O : list (ptr * Z)) (P : Z) (bs : list Z) : Prop :=
  (exists p n, In (p, n) O /\ addr p = P /\ zlen bs + 1 <= n) \/ ro_bytes usegs P (gz_bytes (bs ++ [0]))
  \/ bv_unsigned sp <= P.

(** The readable tail of the aligned 8-byte word holding the NUL, which musl's word-at-a-time strlen reads
    (MuslStr.strlen_spec; the same shape as HarnessTop's MKSTEMP slack; lps-gzio-model's D1). *)
Definition str_slack (m : mem) (P : Z) (bs : list Z) : Prop :=
  exists slack : list byte, bytes_at usegs m (P + zlen bs + 1) slack /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length slack).

(** strlen(P): no effect, the length in a0. *)
Definition strlen_cspec : Prop :=
  forall (O : list (ptr * Z)) (P : Z) (bs : list Z),
  call_contract usegs env frame (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) O (mret (zlen bs)) []
    (fp_of addr O) (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ => cstr usegs m P bs /\ str_home sp O P bs /\ str_slack m P bs /\ a0 = wz P)
    (fun r _ _ a0' => a0' = wz r).

(** snprintf(q, n, "%s%s%s", s1, s2, s3) into the owned block [q] of [n] bytes, with room for all of it:
    the count in a0, the text and its NUL at [q], the other owned blocks kept.  The text is at most 80 bytes
    (port-large's sink flushes once).  printf's %s reads each string's NUL word whole, as strlen does, so each
    string's [str_slack] is given too. *)
Definition snprintf3_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n Fm P1 P2 P3 : Z) (bs1 bs2 bs3 : list Z),
  zlen bs1 + zlen bs2 + zlen bs3 <= 80 -> zlen bs1 + zlen bs2 + zlen bs3 + 1 <= n -> n < 2 ^ 31 ->
  call_contract usegs env frame (gzio_callee_pc_u CSnprintf) (cstack_of CSnprintf) (O1 ++ (q, n) :: O2)
    (mret (zlen bs1 + zlen bs2 + zlen bs3)) [] (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m sp a0 a1 a2 a3 a4 a5 _ _ =>
       a0 = wz (addr q) /\ a1 = wz n /\ 0 < addr q /\ addr q + n < 2 ^ 63
       /\ ro_bytes usegs Fm (gz_bytes (fmt_sss ++ [0])) /\ a2 = wz Fm
       /\ cstr usegs m P1 bs1 /\ str_home sp (O1 ++ O2) P1 bs1 /\ str_slack m P1 bs1 /\ a3 = wz P1
       /\ cstr usegs m P2 bs2 /\ str_home sp (O1 ++ O2) P2 bs2 /\ str_slack m P2 bs2 /\ a4 = wz P2
       /\ cstr usegs m P3 bs3 /\ str_home sp (O1 ++ O2) P3 bs3 /\ str_slack m P3 bs3 /\ a5 = wz P3)
    (fun r _ m' a0' => a0' = wz r /\ u8arr usegs m' (addr q) (gz_bytes (bs1 ++ bs2 ++ bs3 ++ [0]))).

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hmalloc : malloc_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hfree : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hstrlen : strlen_cspec.
Hypothesis Hsnprintf : snprintf3_cspec.
Hypothesis Hslack : law_owned_slack usegs addr env.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_free : 48 + cstack_of CFree <= stack_of FGz_error.
Hypothesis Hstk_malloc : 48 + cstack_of CMalloc <= stack_of FGz_error.
Hypothesis Hstk_strlen : 48 + cstack_of CStrlen <= stack_of FGz_error.
Hypothesis Hstk_snprintf : cstack_of CSnprintf <= stack_of FGz_error.

(** A string filling an owned block: its NUL word's tail is readable ([law_owned_slack]). *)
Lemma slack_of_owned : forall c s m O sp tp lo (p : ptr) bs,
  env c s m O sp tp lo -> In (p, zlen bs + 1) O -> str_slack m (addr p) bs.
Proof using Hslack.
  intros c s m O sp tp lo p bs He Hin. pose proof (Hslack _ _ _ _ _ _ _ He) as HF.
  rewrite Forall_forall in HF.
  specialize (HF (addr p, addr p + (zlen bs + 1)) (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Hin)).
  cbn [snd] in HF. unfold str_slack. replace (addr p + zlen bs + 1) with (addr p + (zlen bs + 1)) by lia. exact HF.
Qed.

(** A literal's NUL word's tail, in rodata. *)
Lemma slack_of_ro : forall m M bs sl, mem_inv usegs m -> 0 <= M ->
  ro_bytes usegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 -> str_slack m M bs.
Proof using.
  intros m M bs sl Hmi HM Hro H8 Hb. exists sl. split; [| exact H8].
  apply ro_bytes_at; [exact Hmi| unfold zlen; lia| exact Hb| exact Hro].
Qed.

(* ------------------------------------------------------------------------- *)
(* The model, cut where the machine code meets its callees                   *)
(* ------------------------------------------------------------------------- *)

(** The old message: freed (unless the old error was Z_MEM_ERROR) and forgotten. *)
Definition ge_head (g : G) : M St G :=
  match g_msg g with
  | Some (p, _) =>
      gbind gops (if negb (g_err g =? Z_MEM_ERROR) then gfree gops (Some p) else gret gops tt)
        (fun _ => gret gops (set_msg None g))
  | None => gret gops g
  end.

(** The rest, once x.have is settled. *)
Definition ge_k2 (err : Z) (msg : option (list Z)) (g2 : G) : M St G :=
  let g3 := set_err err g2 in
  match msg with
  | None => gret gops g3
  | Some m =>
      if err =? Z_MEM_ERROR then gret gops g3
      else
        let path := snd (g_path g3) in
        gbind gops (gmalloc gops (zlen path + zlen m + 3)) (fun p =>
        match p with
        | None => gret gops (set_err Z_MEM_ERROR g3)
        | Some q => gret gops (set_msg (Some (q, path ++ [58; 32] ++ m)) g3)
        end)
  end.

Definition ge_k (err : Z) (msg : option (list Z)) (g1 : G) : M St G := ge_k2 err msg g1.

Lemma gz_error_split : forall g err msg, gz_error gops g err msg = gbind gops (ge_head g) (ge_k err msg).
Proof using. reflexivity. Qed.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM usegs c s (fun a s' ms' => implM usegs (k a) s' Q ms') ms -> implM usegs (gbind gops c k) s Q ms.
Proof using gbind_mbind.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** A callee whose action is a pure return, called from machine code. *)
Lemma call_mret_evt : forall {A : Type} (pc stk : Z) (O : list (ptr * Z)) (v : A) (K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre (R : A -> St -> mem -> word -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  call_contract usegs env frame pc stk O (mret v) [] K O' pre R ->
  env c s m O sp tp lo -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  evt usegs (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R v s)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom usegs)).
Proof using.
  intros A pc stk O v K O' pre R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
         s10 s11 t3 t4 t5 t6 F fc m c s lo Hc He Hp Hl Hs Hf.
  exact (Hc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            F fc m c s lo He Hp Hl Hs Hf).
Qed.

(** The kept regions of gz_error: the z_stream and the caller's [Orest]. *)
Definition ge_K (A : Z) (Orest : list (ptr * Z)) : list (Z * Z) :=
  (A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest.

(** gz_error's result relation (the statement's, with the state block at [A]). *)
Definition ge_R (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : G -> St -> mem -> word -> Prop :=
  fun g' _ m' _ =>
    err_result g err g'
    /\ ((g_err g' = Z_MEM_ERROR -> g_msg g' = None) /\ msg_short g') /\ (msg = None -> g_msg g' = None)
    /\ rw_cells usegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
    /\ forall p bs, g_msg g' = Some (p, bs) ->
         u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
         /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                   ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest).

(** Inside gz_error's frame: [env] at the lowered stack pointer for what the gz layer owns ([O]), the
    client framed and the kept regions unchanged since the entry ([s], [m]). *)
Definition ge_inv (A : Z) (Orest : list (ptr * Z)) (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (O : list (ptr * Z)) (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -48)) tp lo /\ frame c s st m m1 sp [] /\ keeps usegs (ge_K A Orest) m m1.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

(** A C int compared through its 64-bit pattern. *)
Lemma mod64_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  v mod 18446744073709551616 = k mod 18446744073709551616 -> v = k.
Proof using.
  intros v k Hv Hk E.
  pose proof (Z.div_mod v 18446744073709551616 ltac:(lia)) as Dv.
  pose proof (Z.div_mod k 18446744073709551616 ltac:(lia)) as Dk.
  pose proof (Z.mod_pos_bound v 18446744073709551616 ltac:(lia)) as Bv.
  pose proof (Z.mod_pos_bound k 18446744073709551616 ltac:(lia)) as Bk.
  set (qv := v / 18446744073709551616) in *. set (qk := k / 18446744073709551616) in *.
  set (rv := v mod 18446744073709551616) in *. set (rk := k mod 18446744073709551616) in *.
  clearbody qv qk rv rk. lia.
Qed.

Lemma sub_fp_head : forall (lo hi A : Z) (W : list (Z * Z)), In (A, A + 248) W ->
  sub_fp [(lo, hi); (A, A + 136)] ((lo, hi) :: W).
Proof using.
  intros lo hi A W Hin x [H1 H2]. pose proof (outside_mem _ _ _ x Hin H2) as H3.
  cbn [outside]. split; [exact H1|]. split; [lia| exact I].
Qed.

Lemma sub_fp_head1 : forall (lo hi A : Z) (W : list (Z * Z)), In (A, A + 248) W ->
  sub_fp [(A, A + 136)] ((lo, hi) :: W).
Proof using.
  intros lo hi A W Hin x [_ H2]. pose proof (outside_mem _ _ _ x Hin H2) as H3.
  cbn [outside]. split; [lia| exact I].
Qed.

Lemma disj_K_stk : forall lo hi A Orest, A + 248 <= lo \/ hi <= A ->
  Forall (fun iv => snd iv <= lo \/ hi <= fst iv) (fp_of addr Orest) -> disj_all [(lo, hi)] (ge_K A Orest).
Proof using.
  intros lo hi A Orest H1 H2. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H2). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma disj_K_head : forall A Orest, Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  disj_all [(A, A + 136)] (ge_K A Orest).
Proof using.
  intros A Orest H. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma ge_K_sub : forall A Orest O, In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  forall x, ~ outside (ge_K A Orest) x -> ~ outside (fp_of addr O) x.
Proof using.
  intros A Orest O Hin Hinc. apply not_outside_sub. unfold ge_K. apply Forall_cons.
  - exists (A, A + 248). split; [exact Hin| cbn; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
  - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
    unfold fp_of in *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). apply in_map_iff. exists pn. split; [reflexivity| apply Hinc; exact Hpn].
Qed.

Lemma ge_inv_init : forall A Orest sp tp lo c s m m0 O,
  env c s m O sp tp lo -> In (A, A + 248) (fp_of addr O) ->
  disj_all [(lo, bv_unsigned sp); (A, A + 136)] (ge_K A Orest) ->
  munch [(lo, bv_unsigned sp); (A, A + 136)] m m0 -> wmono usegs m m0 -> mem_inv usegs m0 ->
  0 <= lo -> lo + 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O s m0.
Proof using Hlaws client.
  intros A Orest sp tp lo c s m m0 O He Hin Hd MU WM Hmi Hlo Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & Lown & Lpush & _).
  assert (MUw : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m0)
    by (eapply munch_weaken; [apply sub_fp_head; exact Hin| exact MU]).
  destruct (Lown c s m m0 O sp tp lo He MUw WM Hmi) as [_ Hf].
  split; [| split].
  - apply (Lpush c s m m0 O sp _ tp lo He); [rewrite ge_sp_minus by lia; lia| exact MUw| exact WM| exact Hmi].
  - exact Hf.
  - eapply disj_all_keeps; [exact MU| exact WM| exact Hd].
Qed.

Lemma ge_inv_write : forall A Orest sp tp lo c s m O st m1 m2,
  ge_inv A Orest sp tp lo c s m O st m1 -> In (A, A + 248) (fp_of addr O) ->
  disj_all [(A, A + 136)] (ge_K A Orest) ->
  munch [(A, A + 136)] m1 m2 -> wmono usegs m1 m2 -> mem_inv usegs m2 -> 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O st m2.
Proof using Hlaws client.
  intros A Orest sp tp lo c s m O st m1 m2 (He & Hf & Hk) Hin Hd MU WM Hmi Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & Lown & _ & _ & _ & _ & Ltrans & Lmono & _).
  assert (MUw : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -48))) :: fp_of addr O) m1 m2)
    by (eapply munch_weaken; [apply sub_fp_head1; exact Hin| exact MU]).
  destruct (Lown c st m1 m2 O _ tp lo He MUw WM Hmi) as [He' Hf'].
  assert (Hs : bv_unsigned (wz (bv_unsigned sp + -48)) <= bv_unsigned sp) by (rewrite ge_sp_minus by lia; lia).
  split; [exact He'|]. split.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ _ _ [] [] Hf' Hs (fun x H => H))).
  - eapply keeps_trans; [exact Hk|]. eapply disj_all_keeps; [exact MU| exact WM| exact Hd].
Qed.

Lemma ge_inv_call : forall A Orest sp tp lo c s m O O' st st' m1 m2 Kc,
  ge_inv A Orest sp tp lo c s m O st m1 ->
  env c st' m2 O' (wz (bv_unsigned sp + -48)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -48)) [] ->
  keeps usegs Kc m1 m2 -> (forall x, ~ outside (ge_K A Orest) x -> ~ outside Kc x) -> 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O' st' m2.
Proof using Hlaws client.
  intros A Orest sp tp lo c s m O O' st st' m1 m2 Kc (He & Hf & Hk) He' Hf' Hk' Hs Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans & Lmono & _).
  assert (Hs' : bv_unsigned (wz (bv_unsigned sp + -48)) <= bv_unsigned sp) by (rewrite ge_sp_minus by lia; lia).
  split; [exact He'|]. split.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ _ _ [] [] Hf' Hs' (fun x H => H))).
  - eapply keeps_trans; [exact Hk|]. eapply keeps_sub; [exact Hk'| exact Hs].
Qed.

(** The state block's head across a call that keeps the state block. *)
Lemma head_carry : forall O m1 m2 A cs, keeps usegs (fp_of addr O) m1 m2 -> In (A, A + 248) (fp_of addr O) ->
  rw_cells usegs m1 A cs -> cells_size cs = 136%nat -> rw_cells usegs m2 A cs.
Proof using.
  intros O m1 m2 A cs Hk Hin H Hsz. apply (rw_cells_agree usegs m1 m2 A cs H). rewrite Hsz.
  change (Z.of_nat 136) with 136. eapply keeps_agree_iv; [exact Hk| exact Hin| lia| lia].
Qed.

(** The saved registers (above the callee's stack pointer) across a call. *)
Lemma fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells usegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells usegs m2 a cs.
Proof using Hlaws client env addr ptr.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree usegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

(** The path (in [Orest]) at a later memory. *)
Lemma path_carry : forall A Orest m m1 (pp : ptr) path, keeps usegs (ge_K A Orest) m m1 ->
  In (pp, zlen path + 1) Orest -> cstr usegs m (addr pp) path -> cstr usegs m1 (addr pp) path.
Proof using.
  intros A Orest m m1 pp path Hk Hin [Hb Hf]. split; [|exact Hf].
  apply (bytes_at_agree usegs m m1 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| right; exact (in_fp addr Orest _ Hin)| cbn; lia|].
  cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** A read-only string at any memory. *)
Lemma ro_cstr_carry : forall m m' P bs, cstr usegs m P bs -> ro_bytes usegs P (gz_bytes (bs ++ [0])) ->
  mem_inv usegs m' -> cstr usegs m' P bs.
Proof using.
  intros m m' P bs [Hb Hf] Hro Hmi. split; [|exact Hf]. destruct Hb as (H0 & Hl & _).
  apply ro_bytes_at; assumption.
Qed.

Lemma ro_nz : forall P l, ro_bytes usegs P l -> l <> [] -> P <> 0.
Proof using. intros P [|b l] H Hl E; [congruence|]. destruct H as [[_ H] _]. subst P. vm_compute in H. discriminate H. Qed.

Lemma er_k : forall (g : G) err hv e' mg, (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  err_result g err (set_msg mg (set_err e' (set_have hv (set_msg None g)))).
Proof using. intros g err hv e' mg Hh He. exists hv, e', mg. split; [reflexivity| split; [exact He| exact Hh]]. Qed.

Lemma set_have_same : forall g : G, set_msg None g = set_have (x_have (g_x g)) (set_msg None g).
Proof using. intros g. destruct g as [self x]. destruct x. reflexivity. Qed.

(** The epilogue at 0x17aac: the saved registers back, the frame popped, the return. *)
Lemma ge_exit : forall (g g' : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 j : list byte) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest) st1 m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 g' st1 m1 a0 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp ->
  evt usegs (gz_post usegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo []
               (ge_K A Orest) (fun g'' => (g_self g'', GZ_STATE_SIZE) :: msg_allocs g'' ++ Orest)
               (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1) g' st1)
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gz_error + 0xec)%Z)) fc None m1 (seg_rom usegs)).
Proof using Hlaws client.
  intros g g' err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 j O0 rao sp gp tp s0o s1o s2o s3 s4 s5
         s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' t3 t4 t5 t6 F fc
         Henv0 (Henv1 & Hfr1 & Hk1) FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 48) with 48 in Hsfr.
  replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv1.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split; [eapply (Lpop c st1 m1 _ sp _ tp lo s m O0 Kenv1 Henv0); [rewrite Hs48; lia| rewrite Hs48; exact Ksfr]|].
  split; [exact Hfr1|]. split; [exact Hk1| exact KR].
Qed.

(** The result relation for a handle left with no message. *)
Lemma ge_R_nomsg : forall (g : G) err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0,
  (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  rw_cells usegs m' A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz e'); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 (set_err e' (set_have hv (set_msg None g)))
    st m' a0.
Proof using.
  intros g err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0 Hh He Hc.
  split; [exact (er_k g err hv e' None Hh He)|].
  split; [split; [intros _; reflexivity| intros p bs E; discriminate E]|]. split; [intros _; reflexivity|].
  split; [exact Hc|].
  intros p bs E. discriminate E.
Qed.

(** From 0x176cc, malloc having given the new message block [q] of [n] bytes: its address stored,
    strlen(path), strlen(msg), and the tail call snprintf(q, n, "%s%s%s", path, ": ", msg). *)
Lemma ge_snp : forall (g : G) (hv err : Z) (bs : list Z) (sl : list byte) (M : Z) (Orest O0 : list (ptr * Z)) (A : Z)
    (q : ptr)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 j : list byte)
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st2 : St) (m m5 : mem) (lo : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  (hv = 0 \/ hv = x_have (g_x g)) -> err <> Z_MEM_ERROR ->
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> frm0 fc -> 0 <= lo ->
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m
    ((q, zlen (snd (g_path g)) + zlen bs + 3) :: (g_self g, GZ_STATE_SIZE) :: Orest) st2 m5 ->
  rw_cells usegs m5 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells usegs m5 A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr usegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  cstr usegs m M bs -> ro_bytes usegs M (gz_bytes (bs ++ [0])) -> zlen bs <= 46 ->
  ro_bytes usegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  0 < addr q -> addr q + (zlen (snd (g_path g)) + zlen bs + 3) < 2 ^ 63 ->
  Forall (fun iv => addr q + (zlen (snd (g_path g)) + zlen bs + 3) <= fst iv \/ snd iv <= addr q)
         (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)) ->
  evt usegs
    (gz_post usegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1)
       (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g)))) st2)
    (MS (mkR (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x80)%Z)) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz M) (wz A) (wz (addr q)) a1 a2 a3 a4 a5 a6
             a7 (wz (zlen (snd (g_path g)))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x80)%Z)) fc None m5 (seg_rom usegs)).
Proof using Hstk_snprintf Hstk_strlen Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hlaws client cstack_of.
  intros g hv err bs sl M Orest O0 A q nxt inp outp start skip how eof past rst pad0 pad1 j rao sp gp tp s0o s1o s2o
         s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st2 m m5 lo t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
         Hhv Hne EA HA0 HA1 Hplen Hpin HE3 HsA Hlo Hsp Hfc Hlo0 Henv0 Hinv FR Hhead Kpath Hcm Hro Hbl Hrosl Hsl8 Hslb
         Hq0 Hq1 Hqsep.
  pose proof Hlaws as (Lmi & _ & _ & Lperm & _ & _ & Lpop & _ & _ & Ltrans & _).
  pose proof (Hcstk CFree) as HcF. pose proof (Hcstk CStrlen) as HcS. pose proof (Hcstk CSnprintf) as HcP.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  assert (Hsp48 : bv_unsigned (wz (bv_unsigned sp + -48)) mod 16 = 0).
  { rewrite Hs48. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  set (n := zlen (snd (g_path g)) + zlen bs + 3) in *.
  assert (HinA : In (A, A + 248) (fp_of addr ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)))
    by (right; left; rewrite EA; reflexivity).
  assert (Hinc : incl Orest ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)) by (intros x Hx; right; right; exact Hx).
  pose proof (disj_K_head A Orest HE3) as HKh.
  assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
  assert (Hpl0 : 0 <= zlen (snd (g_path g))) by (unfold zlen; lia).
  pose proof Hinv as (Henv5 & _ & _). pose proof (Lmi _ _ _ _ _ _ _ Henv5) as Hmi5. clear Henv5.
  pose proof (keep_intro _ Hinv) as Kinv. clear Hinv.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (munch_refl [(A, A + 136)] m5) as MU. pose proof (wmono_refl usegs m5) as WM.
  zstep.
  unfold keep in Kinv.
  lazymatch goal with Hm : mem_inv usegs ?m6, MU : munch _ m5 ?m6, WM : wmono usegs m5 ?m6 |- _ =>
    pose proof (ge_inv_write A Orest sp tp lo c s m _ st2 m5 m6 Kinv HinA HKh MU WM Hm ltac:(lia)) as Hinv6;
    clear Kinv MU WM
  end.
  zstep. br K.
  zstep. zstep. zstep. zstep.
  (* strlen(path) *)
  destruct Hinv6 as (Henv6 & Hfr6 & Hk6).
  eapply evt_cut.
  { eapply (call_mret_evt (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
              (zlen (snd (g_path g)))).
    - exact (Hstrlen _ (addr (fst (g_path g))) (snd (g_path g))).
    - exact Henv6.
    - split; [exact (path_carry A Orest m _ _ _ Hk6 Hpin Kpath)|].
      split; [left; exists (fst (g_path g)), (zlen (snd (g_path g)) + 1); split; [right; right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact (slack_of_owned _ _ _ _ _ _ _ _ _ Henv6 (or_intror (or_intror Hpin)))|].
      reflexivity.
    - rewrite Hs48. lia.
    - exact Hsp48.
    - exact Hfc. }
  intros ms7 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F7 & fc7 & m7 & Ems7 &
                     Hfc7 & Henv7 & Hfr7 & Hkp7 & Hb0).
  subst ms7 b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x98)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x98)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  zh_drop_all_tac.
  pose proof (head_carry _ _ m7 A _ Hkp7 HinA Hhead eq_refl) as Hhead7. clear Hhead. rename Hhead7 into Hhead.
  pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr7 FR ltac:(rewrite Hs48; lia)) as FR7. clear FR. rename FR7 into FR.
  pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st2 st2 _ m7 _ (conj Henv6 (conj Hfr6 Hk6)) Henv7 Hfr7 Hkp7
                (ge_K_sub A Orest _ HinA Hinc) ltac:(lia)) as Hinv7.
  pose proof (Lmi _ _ _ _ _ _ _ Henv7) as Hmi7.
  clear Henv6 Hfr6 Hk6 Henv7 Hfr7 Hkp7.
  zstep. zstep. zstep.
  (* strlen(msg) *)
  destruct Hinv7 as (Henv7 & Hfr7 & Hk7).
  eapply evt_cut.
  { eapply (call_mret_evt (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
              (zlen bs)).
    - exact (Hstrlen _ M bs).
    - exact Henv7.
    - split; [exact (ro_cstr_carry m _ M bs Hcm Hro Hmi7)| split; [right; left; exact Hro|]].
      split; [| reflexivity].
      apply (slack_of_ro m7 M bs sl Hmi7); [| exact Hrosl| exact Hsl8| exact Hslb].
      destruct Hcm as [(HM & _) _]. exact HM.
    - rewrite Hs48. lia.
    - exact Hsp48.
    - exact Hfc7. }
  intros ms8 Hpost.
  destruct Hpost as (v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F8 & fc8 & m8 & Ems8 &
                     Hfc8 & Henv8 & Hfr8 & Hkp8 & Hd0).
  subst ms8 d0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_error + 0xa4)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_error + 0xa4)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  zh_drop_all_tac.
  pose proof (head_carry _ _ m8 A _ Hkp8 HinA Hhead eq_refl) as Hhead8. clear Hhead. rename Hhead8 into Hhead.
  pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr8 FR ltac:(rewrite Hs48; lia)) as FR8. clear FR. rename FR8 into FR.
  pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st2 st2 _ m8 _ (conj Henv7 (conj Hfr7 Hk7)) Henv8 Hfr8 Hkp8
                (ge_K_sub A Orest _ HinA Hinc) ltac:(lia)) as Hinv8.
  pose proof (Lmi _ _ _ _ _ _ _ Henv8) as Hmi8.
  clear Henv7 Hfr7 Hk7 Henv8 Hfr8 Hkp8.
  (* the epilogue, then the tail call *)
  pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 48) with 48 in Hsfr.
  replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Hinv8) as Kinv8. clear Hinv8.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* snprintf(q, n, "%s%s%s", path, ": ", msg) at the caller's stack pointer *)
  unfold keep in Ksfr, Kinv8, Kenv0.
  destruct Kinv8 as (Henv8 & Hfr8 & Hk8).
  pose proof (Lpop c st2 m8 _ sp _ tp lo s m O0 Henv8 Kenv0 ltac:(rewrite Hs48; lia) ltac:(rewrite Hs48; exact Ksfr))
    as Henv8'.
  assert (Hz2 : zlen [58; 32] = 2) by reflexivity.
  assert (En : zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1 = n)
    by (unfold n, zlen; rewrite !length_app; cbn [length]; lia).
  eapply evt_mono.
  { eapply (call_mret_evt (gzio_callee_pc_u CSnprintf) (cstack_of CSnprintf)
              ([] ++ (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) (zlen (snd (g_path g)) + zlen [58; 32] + zlen bs)).
    - exact (Hsnprintf [] ((g_self g, GZ_STATE_SIZE) :: Orest) q n (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x45b)%Z) (addr (fst (g_path g))) (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4dd)%Z) M
               (snd (g_path g)) [58; 32] bs ltac:(rewrite Hz2; lia) ltac:(unfold n; rewrite Hz2; lia) ltac:(unfold n; lia)).
    - exact Henv8'.
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hq1|].
      split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
      split; [exact (path_carry A Orest m _ _ _ Hk8 Hpin Kpath)|].
      split; [left; exists (fst (g_path g)), (zlen (snd (g_path g)) + 1);
              split; [right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact (slack_of_owned _ _ _ _ _ _ _ _ _ Henv8' (or_intror (or_intror Hpin)))|].
      split; [reflexivity|].
      split.
      { split.
        - apply ro_bytes_at; [exact Hmi8| lia| cbn; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
        - apply Forall_cons; [lia| apply Forall_cons; [lia| apply Forall_nil]]. }
      split; [right; left; apply ro_bytes_b_sound; vm_compute; reflexivity|].
      (* ": " is followed in rodata by "unkn" (0x10654), the rest of its NUL word *)
      split; [apply (slack_of_ro m8 (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4dd)%Z) [58; 32] (gz_bytes [117; 110; 107; 110; 111; 119]) Hmi8);
              [lia| apply ro_bytes_b_sound; vm_compute; reflexivity| cbn; lia| cbn; lia]|].
      split; [reflexivity|].
      split; [exact (ro_cstr_carry m _ M bs Hcm Hro Hmi8)|].
      split; [right; left; exact Hro|].
      split; [| reflexivity].
      apply (slack_of_ro m8 M bs sl Hmi8); [| exact Hrosl| exact Hsl8| exact Hslb].
      destruct Hcm as [(HM & _) _]. exact HM.
    - lia.
    - exact Hsp.
    - exact Hfc8. }
  intros ms' Hpost.
  destruct Hpost as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F' & fc' & m' & Ems' &
                     Hfc' & Henv' & Hfr' & Hkp' & Hy0 & Hu8).
  subst ms'.
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc'|].
  split.
  { cbn [g_self set_msg set_err set_have set_x msg_allocs g_msg]. rewrite En. cbn [app].
    eapply Lperm; [| exact Henv']. cbn [app]. apply perm_swap. }
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr8 Hfr')|].
  split.
  { eapply keeps_trans; [exact Hk8|]. eapply keeps_sub; [exact Hkp'|].
    apply ge_K_sub; [left; rewrite EA; reflexivity| intros x Hx; right; exact Hx]. }
  assert (HinA' : In (A, A + 248) (fp_of addr ([] ++ (g_self g, GZ_STATE_SIZE) :: Orest)))
    by (left; rewrite EA; reflexivity).
  pose proof (head_carry _ _ m' A _ Hkp' HinA' Hhead eq_refl) as Hhead'.
  unfold ge_R.
  split; [exact (er_k g err hv err (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) Hhv (or_introl eq_refl))|].
  split.
  { split; [intros E; exfalso; exact (Hne E)|].
    (* msg_short: "path: msg" is at most 31 + 2 + 46 bytes (       2026-11-12: as the plain 1.4 GzP/GzLibP) *)
    intros p0 bs0 E. cbn [g_msg set_msg] in E. injection E as Ep Eb. subst bs0.
    pose proof Kpath as Kp. unfold keep in Kp. destruct Kp as [_ Fp]. pose proof Hcm as [_ Fm].
    split.
    - pose proof Hplen as Hp1. pose proof Hbl as Hb1. unfold zlen in Hp1, Hb1 |- *.
      rewrite !length_app. cbn [length]. lia.
    - apply Forall_app. split; [exact Fp|].
      constructor; [lia|]. constructor; [lia| exact Fm]. }
  split; [intros E; discriminate E|].
  split; [exact Hhead'|].
  intros p0 bs0 E. cbn [g_msg set_msg] in E. injection E as Ep Eb. subst p0 bs0.
  split; [rewrite <- !app_assoc; exact Hu8|].
  split; [exact Hq0|].
  assert (En2 : zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1 = n) by exact En.
  split; [lia|].
  cbn [fp_of map fst snd] in Hqsep. rewrite <- EA in Hqsep.
  replace (addr q + zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1) with (addr q + n) by lia.
  exact Hqsep.
Qed.

(** From 0x1769c (x.have settled to [hv]): the error stored; with a message (not for Z_MEM_ERROR)
    "path: msg" allocated and written. *)
Lemma ge_tail2 : forall (g g2 : G) (hv err : Z) (msg : option (list Z)) (M : Z) (Orest O0 : list (ptr * Z)) (A : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 j : list byte)
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  (hv = 0 \/ hv = x_have (g_x g)) -> g2 = set_have hv (set_msg None g) ->
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  A + 248 <= lo \/ bv_unsigned sp <= A ->
  Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) (fp_of addr Orest) ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m ((g_self g, GZ_STATE_SIZE) :: Orest) st1 m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells usegs m1 A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz (g_err g)); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr usegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  match msg with
  | None => ws = wz 0
  | Some bs => cstr usegs m M bs /\ ro_bytes usegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ ws = wz M
               /\ (err <> Z_MEM_ERROR ->
                   exists sl, ro_bytes usegs (M + zlen bs + 1) sl
                              /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                              /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  implM usegs (ge_k2 err msg g2) st1
    (gz_post usegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1))
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 ws (wz A) a0 (wz err) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x50)%Z)) fc None m1 (seg_rom usegs)).
Proof using Hstk_snprintf Hstk_strlen Hstk_malloc Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hmalloc Hlaws client cstack_of gbind_mbind gret_mret.
  intros g g2 hv err msg M Orest O0 A nxt inp outp start skip how eof past rst pad0 pad1 j rao sp gp tp s0o s1o s2o s3
         s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 F fc
         Hhv Eg2 Herr EA HA0 HA1 Hplen Hpin HE3 HsA HsOr Hlo Hsp Hfc Henv0 Hinv FR Hhead Kpath Hmsg.
  subst g2.
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  pose proof (Hcstk CFree) as HcF. pose proof (Hcstk CStrlen) as HcS. pose proof (Hcstk CMalloc) as HcM.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  assert (Hsp48 : bv_unsigned (wz (bv_unsigned sp + -48)) mod 16 = 0).
  { rewrite Hs48. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (HinA : In (A, A + 248) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))) by (left; rewrite EA; reflexivity).
  pose proof (disj_K_head A Orest HE3) as HKh.
  pose proof Hinv as (Henv1 & _ & _). pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1. clear Henv1.
  pose proof (keep_intro _ Hinv) as Kinv. clear Hinv.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (munch_refl [(A, A + 136)] m1) as MU. pose proof (wmono_refl usegs m1) as WM.
  unfold implM. apply impl_from_evt.
  zstep. zstep.
  unfold keep in Kinv.
  lazymatch goal with Hm : mem_inv usegs ?m2, MU : munch _ m1 ?m2, WM : wmono usegs m1 ?m2 |- _ =>
    pose proof (ge_inv_write A Orest sp tp lo c s m _ st1 m1 m2 Kinv HinA HKh MU WM Hm ltac:(lia)) as Hinv2;
    clear Kinv MU WM
  end.
  zstep. brf K.
  - (* Z_MEM_ERROR: no message *)
    assert (Ee : err = Z_MEM_ERROR) by (apply (mod64_inj err Z_MEM_ERROR Herr); [unfold Z_MEM_ERROR; lia| exact K]).
    apply evt_done. ileave.
    destruct msg as [bs|]; unfold ge_k2; [rewrite (proj2 (Z.eqb_eq err Z_MEM_ERROR) Ee)|]; cbv zeta iota;
      apply implM_gret;
      (eapply ge_exit; [exact Kenv0| exact Hinv2| exact FR| | exact Hfc| lia]);
      (apply ge_R_nomsg; [exact Hhv| left; reflexivity| exact Hhead]).
  - assert (Hne : err <> Z_MEM_ERROR) by (intros E; apply K; rewrite E; reflexivity).
    destruct msg as [bs|].
    2: { (* no message *)
      subst ws. zstep. br K2.
      apply evt_done. ileave. unfold ge_k2. cbv zeta iota. apply implM_gret.
      eapply ge_exit; [exact Kenv0| exact Hinv2| exact FR| | exact Hfc| lia].
      apply ge_R_nomsg; [exact Hhv| left; reflexivity| exact Hhead]. }
    (* a message: "path: msg" *)
    destruct Hmsg as (Hcm & Hro & Hbl & -> & Hmsl). destruct (Hmsl Hne) as (sl & Hrosl & Hsl8 & Hslb). clear Hmsl.
    assert (HM0 : M <> 0) by (apply (ro_nz M _ Hro); unfold gz_bytes; destruct bs; cbn; discriminate).
    assert (HMb : 0 < M < 2 ^ 64).
    { destruct Hcm as [(Ha & Hl & _) _]. unfold gz_bytes in Hl. rewrite length_map, length_app in Hl.
      cbn [length] in Hl. lia. }
    assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
    assert (Hpl0 : 0 <= zlen (snd (g_path g))) by (unfold zlen; lia).
    zstep. br K2.
    zstep. zstep.
    (* strlen(path) *)
    destruct Hinv2 as (Henv2 & Hfr2 & Hk2).
    eapply evt_cut.
    { eapply (call_mret_evt (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) ((g_self g, GZ_STATE_SIZE) :: Orest)
                (zlen (snd (g_path g)))).
      - exact (Hstrlen _ (addr (fst (g_path g))) (snd (g_path g))).
      - exact Henv2.
      - split; [exact (path_carry A Orest m _ _ _ Hk2 Hpin Kpath)|].
        split; [left; exists (fst (g_path g)), (zlen (snd (g_path g)) + 1); split; [right; exact Hpin| split; [reflexivity| lia]]|].
        split; [exact (slack_of_owned _ _ _ _ _ _ _ _ _ Henv2 (or_intror Hpin))|].
        reflexivity.
      - rewrite Hs48. lia.
      - exact Hsp48.
      - exact Hfc. }
    intros ms3 Hpost.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 & Ems3 &
                       Hfc3 & Henv3 & Hfr3 & Hkp3 & Hb0).
    subst ms3 b0.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x68)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x68)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    pose proof (head_carry _ _ m3 A _ Hkp3 HinA Hhead eq_refl) as Hhead3. clear Hhead. rename Hhead3 into Hhead.
    pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr3 FR ltac:(rewrite Hs48; lia)) as FR3. clear FR. rename FR3 into FR.
    pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st1 st1 _ m3 _ (conj Henv2 (conj Hfr2 Hk2)) Henv3 Hfr3 Hkp3
                  (ge_K_sub A Orest _ HinA (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv3.
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
    clear Henv2 Hfr2 Hk2 Henv3 Hfr3 Hkp3.
    zstep. zstep. zstep.
    (* strlen(msg) *)
    destruct Hinv3 as (Henv3 & Hfr3 & Hk3).
    eapply evt_cut.
    { eapply (call_mret_evt (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) ((g_self g, GZ_STATE_SIZE) :: Orest)
                (zlen bs)).
      - exact (Hstrlen _ M bs).
      - exact Henv3.
      - split; [exact (ro_cstr_carry m _ M bs Hcm Hro Hmi3)| split; [right; left; exact Hro|]].
        split; [| reflexivity].
        apply (slack_of_ro m3 M bs sl Hmi3); [lia| exact Hrosl| exact Hsl8| exact Hslb].
      - rewrite Hs48. lia.
      - exact Hsp48.
      - exact Hfc3. }
    intros ms4 Hpost.
    destruct Hpost as (v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F4 & fc4 & m4 & Ems4 &
                       Hfc4 & Henv4 & Hfr4 & Hkp4 & Hd0).
    subst ms4 d0.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x74)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x74)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    pose proof (head_carry _ _ m4 A _ Hkp4 HinA Hhead eq_refl) as Hhead4. clear Hhead. rename Hhead4 into Hhead.
    pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr4 FR ltac:(rewrite Hs48; lia)) as FR4. clear FR. rename FR4 into FR.
    pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st1 st1 _ m4 _ (conj Henv3 (conj Hfr3 Hk3)) Henv4 Hfr4 Hkp4
                  (ge_K_sub A Orest _ HinA (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv4.
    pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
    clear Henv3 Hfr3 Hk3 Henv4 Hfr4 Hkp4.
    zstep. zstep. zstep.
    (* malloc(strlen(path) + strlen(msg) + 3) *)
    apply evt_done. ileave. unfold ge_k2. cbv zeta.
    rewrite (proj2 (Z.eqb_neq err Z_MEM_ERROR) Hne). cbv iota.
    cbn [g_path set_err set_have set_msg set_x].
    apply implM_gbind.
    destruct Hinv4 as (Henv4 & Hfr4 & Hk4).
    eapply implM_mono.
    { eapply (Hmalloc ((g_self g, GZ_STATE_SIZE) :: Orest) (zlen (snd (g_path g)) + zlen bs + 3)).
      - lia.
      - exact Henv4.
      - reflexivity.
      - rewrite Hs48. lia.
      - exact Hsp48.
      - exact Hfc4. }
    intros r st2 ms5 Hpost.
    destruct Hpost as (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F5 & fc5 & m5 & Ems5 &
                       Hfc5 & Henv5 & Hfr5 & Hkp5 & HR5).
    subst ms5.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x80)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x80)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    pose proof (head_carry _ _ m5 A _ Hkp5 HinA Hhead eq_refl) as Hhead5. clear Hhead. rename Hhead5 into Hhead.
    pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr5 FR ltac:(rewrite Hs48; lia)) as FR5. clear FR. rename FR5 into FR.
    destruct r as [q|]; cbv beta iota in Henv5, HR5 |- *.
    + (* the new block [q] *)
      destruct HR5 as (-> & Hq0 & Hq1 & _ & _ & Hqsep).
      pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st1 st2 _ m5 _ (conj Henv4 (conj Hfr4 Hk4)) Henv5 Hfr5 Hkp5
                    (ge_K_sub A Orest _ HinA (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv5.
      clear Henv4 Hfr4 Hk4 Henv5 Hfr5 Hkp5.
      apply implM_gret.
      unfold keep in Kenv0.
      eapply ge_snp; [exact Hhv| exact Hne| exact EA| exact HA0| exact HA1| exact Hplen| exact Hpin| exact HE3
                     | exact HsA| exact Hlo| exact Hsp| exact Hfc5| exact Hlo0| exact Kenv0| exact Hinv5| exact FR| exact Hhead
                     | exact Kpath| exact Hcm| exact Hro| exact Hbl| exact Hrosl| exact Hsl8| exact Hslb| exact Hq0| exact Hq1
                     | exact Hqsep].
    + (* NULL: Z_MEM_ERROR *)
      subst e0.
      pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st1 st2 _ m5 _ (conj Henv4 (conj Hfr4 Hk4)) Henv5 Hfr5 Hkp5
                    (ge_K_sub A Orest _ HinA (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv5.
      pose proof (Lmi _ _ _ _ _ _ _ Henv5) as Hmi5.
      clear Henv4 Hfr4 Hk4 Henv5 Hfr5 Hkp5.
      pose proof (munch_refl [(A, A + 136)] m5) as MU. pose proof (wmono_refl usegs m5) as WM.
      apply implM_gret.
      assert (Eb0 : Z_to_le_bytes 8 0 = le8 (wz 0)) by (vm_compute; reflexivity).
      zstep. try (rewrite Eb0; mem_after_store).
      zstep. br K3.
      zstep. zstep.
      lazymatch goal with Hm : mem_inv usegs ?m6, MU : munch _ m5 ?m6, WM : wmono usegs m5 ?m6 |- _ =>
        pose proof (ge_inv_write A Orest sp tp lo c s m _ st2 m5 m6 Hinv5 HinA HKh MU WM Hm ltac:(lia)) as Hinv6
      end.
      unfold keep in Kenv0.
      eapply ge_exit; [exact Kenv0| exact Hinv6| exact FR| | exact Hfc5| lia].
      exact (ge_R_nomsg g err _ hv Z_MEM_ERROR A Orest nxt inp outp start skip how eof past rst pad0 pad1 _ _ _ Hhv
               (or_intror eq_refl) Hhead).
Qed.

(** From 0x1768c (the old message gone): x.have cleared for a fatal error. *)
Lemma ge_tail : forall (g : G) (err : Z) (msg : option (list Z)) (M : Z) (Orest O0 : list (ptr * Z)) (A : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 j : list byte)
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  A + 248 <= lo \/ bv_unsigned sp <= A ->
  Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) (fp_of addr Orest) ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m ((g_self g, GZ_STATE_SIZE) :: Orest) st1 m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells usegs m1 A
    [C4 (wz (x_have (g_x g))); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz (g_err g)); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr usegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  match msg with
  | None => ws = wz 0
  | Some bs => cstr usegs m M bs /\ ro_bytes usegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ ws = wz M
               /\ (err <> Z_MEM_ERROR ->
                   exists sl, ro_bytes usegs (M + zlen bs + 1) sl
                              /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                              /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  implM usegs (ge_k err msg (set_msg None g)) st1
    (gz_post usegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1))
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 ws (wz A) a0 (wz err) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x50)%Z)) fc None m1 (seg_rom usegs)).
Proof using Hstk_snprintf Hstk_strlen Hstk_malloc Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hmalloc Hlaws client cstack_of gbind_mbind gret_mret.
  intros g err msg M Orest O0 A nxt inp outp start skip how eof past rst pad0 pad1 j rao sp gp tp s0o s1o s2o s3 s4
         s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 F fc
         Herr EA HA0 HA1 Hplen Hpin HE3 HsA HsOr Hlo Hsp Hfc Henv0 Hinv FR Hhead Kpath Hmsg.
  unfold ge_k.
  eapply ge_tail2; [right; reflexivity| exact (set_have_same g)| exact Herr| exact EA| exact HA0| exact HA1
                   | exact Hplen| exact Hpin| exact HE3| exact HsA| exact HsOr| exact Hlo| exact Hsp| exact Hfc
                   | exact Henv0| exact Hinv| exact FR| exact Hhead| exact Kpath| exact Hmsg].
Qed.

Theorem gz_error_ok2 : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.
Proof using Hstk_snprintf Hstk_strlen Hstk_malloc Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hfree Hmalloc Hlaws client Halign cstack_of gbind_mbind gret_mret.
  unfold gz_error_stmt2, call_contract.
  intros g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 Herr Herr0 HA0 HA1 Hplen Hpin
         HE3 HE4 HE5.
  unfold msg_ok in HE4.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  remember (addr (g_self g)) as A eqn:EA.
  unfold GZ_STATE_SIZE in HA1, HE3. unfold in_int in Herr, Herr0.
  destruct Hpre as (Hhead & Hpath & Ea0 & Ea1 & Hmsg). subst a0 a1. rewrite gzw_wz.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  cbn [fp_of map fst snd] in Hssep. apply Forall_cons_iff in Hssep. destruct Hssep as [HsA Hssep].
  rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA. cbn [fst snd] in HsA.
  assert (HsOr : Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) (fp_of addr Orest)).
  { unfold fp_of. rewrite map_app in Hssep. apply Forall_app in Hssep. exact (proj2 Hssep). }
  clear Hssep.
  pose proof (disj_all_cons2 _ _ _ _ (disj_K_stk lo (bv_unsigned sp) A Orest HsA HsOr) (disj_K_head A Orest HE3))
    as HKsh.
  pose proof (Hcstk CFree) as HcF.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  pose proof (keep_intro _ Hpath) as Kpath. clear Hpath.
  pose proof (munch_refl [(lo, bv_unsigned sp); (A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold head_cells, gz_head in Hhead.
  (* UBSan: the state block is the first owned block, so 16-aligned *)
  pose proof (Halign _ _ _ _ _ _ _ Henv) as Hal. cbn [fp_of map] in Hal. apply Forall_inv in Hal.
  cbn [fst] in Hal. rewrite <- EA in Hal.
  unfold gzio_pc_u. rewrite gz_error_split.
  unfold implM. apply impl_from_evt.
  carve_frame 48%nat Hst.
  zstep. zstep. zstep. zstep. zstep. zstep.
  (* UBSan: state is nonnull and 8-aligned *)
  zstep. ubr KN. zstep. zstep. zstep. ubr KA.
  zstep. zstep.
  destruct (g_msg g) as [[p bs]|] eqn:Emsg.
  - (* an old message, its error not Z_MEM_ERROR: freed *)
    pose proof (HE5 p bs eq_refl) as Hp.
    assert (Hge : g_err g <> Z_MEM_ERROR) by (intros E; discriminate (proj1 HE4 E)).
    unfold msg_addr in *. rewrite Emsg in *. cbv beta iota in Hhead.
    zstep. br K.
    zstep. rewrite sx32_wz by lia. zstep. zstep. brf K2.
    { exfalso. apply Hge. apply (mod64_inj (g_err g) Z_MEM_ERROR Herr0); [unfold Z_MEM_ERROR; lia| exact K2]. }
    zstep. zstep.
    unfold msg_allocs in Henv. rewrite Emsg in Henv. cbn [app] in Henv.
    assert (HinA : In (A, A + 248) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs + 1) :: Orest)))
      by (left; rewrite EA; reflexivity).
    pose proof (ge_inv_init A Orest sp tp lo c s m m0 _ Henv HinA HKsh MU WM Hmi Hlo0 ltac:(lia))
      as (Henv0 & Hfr0 & Hk0).
    clear MU WM.
    ileave. apply implM_gbind. unfold ge_head. rewrite Emsg. cbv iota.
    replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hge).
    cbv iota.
    apply implM_gbind.
    eapply implM_mono.
    { eapply (Hfree [(g_self g, GZ_STATE_SIZE)] Orest p (zlen bs + 1)).
      - exact Henv0.
      - reflexivity.
      - rewrite Hs48. lia.
      - rewrite Hs48. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros [] st1 ms1 Hpost.
    destruct Hpost as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                       F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & _).
    subst ms1. cbv beta. apply implM_gret.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x48)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_error + 0x48)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    assert (HinA1 : In (A, A + 248) (fp_of addr ([(g_self g, GZ_STATE_SIZE)] ++ Orest)))
      by (left; rewrite EA; reflexivity).
    pose proof (head_carry _ m0 m1 A _ Hkp1 HinA1 Hhead eq_refl) as Hhead1. clear Hhead. rename Hhead1 into Hhead.
    pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr1 FR ltac:(rewrite Hs48; lia)) as FR1. clear FR. rename FR1 into FR.
    pose proof (ge_inv_call A Orest sp tp lo c s m _ _ s st1 m0 m1 _ (conj Henv0 (conj Hfr0 Hk0)) Henv1 Hfr1 Hkp1
                  (ge_K_sub A Orest _ HinA1 (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv1.
    pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
    clear Hfr0 Hk0 Henv0 Henv1 Hfr1 Hkp1 Hmi Hst.
    pose proof (keep_intro _ Hinv1) as Kinv1. clear Hinv1.
    zh_drop_all_tac.
    pose proof (munch_refl [(A, A + 136)] m1) as MU1. pose proof (wmono_refl usegs m1) as WM1.
    zstep. zstep.
    assert (Eb0 : Z_to_le_bytes 8 0 = le8 (wz 0)) by (vm_compute; reflexivity). rewrite Eb0. mem_after_store.
    apply evt_done. cbv beta.
    unfold keep in Kinv1.
    lazymatch goal with Hm : mem_inv usegs ?m2, MU : munch _ m1 ?m2, WM : wmono usegs m1 ?m2 |- _ =>
      pose proof (ge_inv_write A Orest sp tp lo c s m _ st1 m1 m2 Kinv1 HinA1 (disj_K_head A Orest HE3) MU WM Hm
                    ltac:(lia)) as Hinv2
    end.
    eapply ge_tail; [exact Herr| exact EA| exact HA0| exact HA1| exact Hplen| exact Hpin| exact HE3| exact HsA
                    | exact HsOr| exact Hlo| exact Hsp| exact Hfc1| exact Henv| exact Hinv2| exact FR| exact Hhead
                    | exact Kpath| exact Hmsg].
  - (* no old message *)
    unfold msg_addr in *. rewrite Emsg in *. cbv beta iota in Hhead.
    zstep. br K.
    unfold msg_allocs in Henv. rewrite Emsg in Henv. cbn [app] in Henv.
    assert (HinA : In (A, A + 248) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)))
      by (left; rewrite EA; reflexivity).
    pose proof (ge_inv_init A Orest sp tp lo c s m m0 _ Henv HinA HKsh MU WM Hmi Hlo0 ltac:(lia)) as Hinv0.
    ileave. apply implM_gbind. unfold ge_head. rewrite Emsg. cbv iota. apply implM_gret.
    apply evt_done. cbv beta.
    replace (ge_k err msg g) with (ge_k err msg (set_msg None g))
      by (f_equal; destruct g as [self x]; cbn in Emsg; subst; reflexivity).
    eapply ge_tail; [exact Herr| exact EA| exact HA0| exact HA1| exact Hplen| exact Hpin| exact HE3| exact HsA
                    | exact HsOr| exact Hlo| exact Hsp| exact Hfc| exact Henv| exact Hinv0| exact FR| exact Hhead
                    | exact Kpath| exact Hmsg].
Qed.

Theorem gz_error_ok : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
Proof using Hstk_snprintf Hstk_strlen Hstk_malloc Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hfree Hmalloc Hlaws client Halign cstack_of gbind_mbind gret_mret. apply gz_error_stmt2_weak. exact gz_error_ok2. Qed.

End GzErr.
