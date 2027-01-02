(** * GzU.UGzOpenRoP — gzopen / gz_open at minigzip's UBSan image MU with the path's slack in rodata
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(*        2026-11-12 (zlib 1.4): RE-MADE by a three-way merge: the 1.4 GzU/UGzOpenP (pu4's, with the fix9 str_slack)
   + the 1.3.1 record's difference UGzOpenRoP - UGzOpenP (edits/gzu-p6) *)
      (              , 2026-11-04; TL 07:38Z item 1, U6's up_gzopen_ro)

    GzU/UGzOpenP (the UBSan walk at [usegs] / [gzio_pc_u]) with        's GzP/GzOpenRoP change carried over, word for
    word as GzOpenRoP makes it to GzP/GzOpenP:
    - [gzopen_stmt_ro_u] is GzOpenRoP's [gzopen_stmt_ro] at [usegs] / [gzio_pc_u]: GzContracts' [gzopen_stmt]
      (gz_contract unfolded) except the slack conjunct [bv_unsigned sp <= P + zlen path + 1] becomes
      [(bv_unsigned sp <= P + zlen path + 1 \/ ro_bytes ..)];
    - [go_slack_carry] takes that disjunct and the later memory's [mem_inv] (a rodata slack is read through
      [ro_bytes_at]); [go_rest] takes the disjunct;
    - [gzopen_ok_ro_u : gzopen_stmt_ro_u ..], gzopen_ok_u's proof otherwise unchanged.
    minigzip's file_uncompress calls gzopen(OUT_NAME, "rb") with OUT_NAME in rodata (MgU/MgH/MgFu's [mgc_gzopen_ro]).
    NEW.

    UGzOpenP's description follows.
    gzopen (0x173a8) tail-calls gz_open(path, -1, mode) (0x173b4): malloc the state block, parse the mode
    ([UGzOpenLoop]), strlen + malloc + snprintf("%s") the path copy, open(), the 'a' / 'r' lseeks, and gz_reset
    (inlined; its gz_error(Z_OK, NULL) never frees, the message being NULL).  [gzopen_ok_u] proves
    [GzContracts.gzopen_stmt] at [usegs] and [GzPcU.gzio_pc_u].

    The UBSan build differs in shape from the plain one: the 56-byte frame (s5..s0, ra; s6 is not used) is made
    before the NULL test of the path, so every return goes through the epilogue at 0x1769c; the state's alignment
    is checked after malloc ([UTrap.handle_align]'s law, [law_owned_align]) and the mode pointer for NULL before its
    first byte; the loop checks [mode + 1] for a wrap; the state lives in s3 from 0x17568 on (plain: s4), the
    O_CLOEXEC / O_EXCL flags in s4 / s5 (plain: s5 / s6), the fd argument (-1) in s2; open is skipped for a
    nonnegative fd ([bgez s2]).  Callees by their statements at [usegs]: [GzCallees.malloc_spec] / [free_spec],
    [UGzLibP.strlen_cspec], [UCallees.snprintf1_cspec] / [open_cspec] / [lseek_cspec].  The caller's world by
    [GzEnvLaws.env_laws], [law_heap_below] and [law_owned_align]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzLibP GzOpenLoop GzOpenKit GzOpenKit14 GzOpenP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGzLibP UCallees UGzOpenKit UGzOpenLoop.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** The direct word gz_open settles on: a read's 0 (auto-detect) becomes 1. *)
Definition go_dir (pm : gzmode) : Z :=
  if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 0) then 1 else pm_direct pm.

(** GzContracts' [gzopen_stmt] at MU, the slack after the path's NUL above sp or in rodata (GzP/GzOpenRoP's
    [gzopen_stmt_ro] at [usegs] / [gzio_pc_u]). *)
Section StmtRoU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Definition gzopen_stmt_ro_u : Prop :=
  forall (path mode : list Z) (P Mo : Z),
  zlen path < 32 -> zlen mode < 2 ^ 20 ->
  call_contract usegs env frame (gzio_pc_u FGzopen) (stack_of FGzopen) (owned dblocks iblocks None)
    (gzopen gops path mode) [] [] (fun r => owned dblocks iblocks r)
    (fun _ s m sp a0 a1 _ _ _ _ _ _ =>
       cstr usegs m P path /\ (ro_bytes usegs P (gz_bytes (path ++ [0])) \/ bv_unsigned sp <= P)
       /\ (exists sl, bytes_at usegs m (P + zlen path + 1) sl /\ (- (P + zlen path + 1)) mod 8 <= Z.of_nat (length sl)
                       /\ (bv_unsigned sp <= P + zlen path + 1 \/ ro_bytes usegs (P + zlen path + 1) sl))
       /\ cstr usegs m Mo mode /\ (ro_bytes usegs Mo (gz_bytes (mode ++ [0])) \/ bv_unsigned sp <= Mo)
       /\ a0 = wz P /\ a1 = wz Mo)
    (fun r s' m' a0' => exists file, gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s' m' file r
                                     /\ a0' = wz file /\ open_ok r /\ api_ok r).

End StmtRoU.

Section GzOpenU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hheap : law_heap_below addr env.
Hypothesis Hmalloc : malloc_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hfree : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hstrlen : strlen_cspec cstack_of addr env frame.
Hypothesis Hsnprintf1 : snprintf1_cspec cstack_of addr env frame.
Hypothesis Hopen : open_cspec gops cstack_of addr env frame.
Hypothesis Hlseek : lseek_cspec gops cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_malloc : 64 + cstack_of CMalloc <= stack_of FGzopen.
Hypothesis Hstk_free : 64 + cstack_of CFree <= stack_of FGzopen.
Hypothesis Hstk_strlen : 64 + cstack_of CStrlen <= stack_of FGzopen.
Hypothesis Hstk_snprintf : 64 + cstack_of CSnprintf <= stack_of FGzopen.
Hypothesis Hstk_open : 64 + cstack_of COpen <= stack_of FGzopen.
Hypothesis Hstk_lseek : 64 + cstack_of CLseek <= stack_of FGzopen.
(** gzopen's post, for its return value [r]. *)
Definition go_Q (rao sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    : option G -> St -> machine_state -> Prop :=
  gz_post usegs env frame rao sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] (fun r => owned r)
    (fun r s' m' a0' => exists file, gzf s' m' file r /\ a0' = wz file /\ open_ok r /\ api_ok r).

(** Inside gz_open's frame: [env] at sp - 64 for what the gz layer owns ([O]), the client framed since
    the entry. *)
Definition go_inv (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (O : list (ptr * Z)) (st : St) (m1 : mem)
    : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -64)) tp lo /\ frame c s st m m1 sp [].

(** A store of the zero register reaches the stepper as literal bytes; restate them as a cell's. *)
Lemma z8_le8 : Z_to_le_bytes 8 0 = le8 (wz 0).
Proof using. vm_compute. reflexivity. Qed.
Lemma z4_le4 : Z_to_le_bytes 4 0 = le4 (wz 0).
Proof using. vm_compute. reflexivity. Qed.

Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Ltac zs0 := zstep; zfix.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM usegs c s (fun a s' ms' => implM usegs (k a) s' Q ms') ms -> implM usegs (gbind gops c k) s Q ms.
Proof using gbind_mbind.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma go_open_none : @open_ok ptr DS IS None /\ @api_ok ptr DS IS None.
Proof using. split; [split|]; intros g E; discriminate E. Qed.

(** The epilogue at 0x1769c: the saved registers back, the frame popped, the return with [a0] (s6 is not
    saved: gz_open never writes it). *)
Lemma go_exit : forall (r : option G) (file : Z) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St)
    (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  go_inv sp tp lo c s m (owned r) st1 m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -64) [C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  gzf st1 m1 file r -> a0 = wz file ->
  frm0 fc -> lo + 64 <= bv_unsigned sp -> open_ok r /\ api_ok r ->
  evt usegs (go_Q rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 c s m lo r st1)
    (MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x3c4)%Z)) fc None m1 (seg_rom usegs)).
Proof using Hlaws client.
  intros r file O0 rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 s0 s1
         a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 F fc Henv0 (Henv1 & Hfr1) FR Hgzf Ea0 Hfc Hlo Hok.
  subst a0.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs64 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 64) with 64 in Hsfr.
  replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Hgzf) as Kgzf. clear Hgzf.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, Kgzf, Kenv1.
  apply evt_done. unfold go_Q, gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split; [eapply (Lpop c st1 m1 _ sp _ tp lo s m O0 Kenv1 Henv0); [rewrite Hs64; lia| rewrite Hs64; exact Ksfr]|].
  split; [exact Hfr1|]. split; [apply keeps_nil|]. exists file. split; [exact Kgzf| split; [reflexivity| exact Hok]].
Qed.

(** The saved registers (above the callee's stack pointer) across a call. *)
Lemma go_fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells usegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells usegs m2 a cs.
Proof using Hlaws client env addr ptr.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree usegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

(** A callee's frame at sp - 64 is gz_open's. *)
Lemma go_inv_call : forall sp tp lo c s m O O' st st' m1 m2,
  go_inv sp tp lo c s m O st m1 ->
  env c st' m2 O' (wz (bv_unsigned sp + -64)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -64)) [] ->
  64 <= bv_unsigned sp -> go_inv sp tp lo c s m O' st' m2.
Proof using Hlaws client addr.
  intros sp tp lo c s m O O' st st' m1 m2 (He & Hf) He' Hf' Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans & Lmono & _).
  assert (Hs' : bv_unsigned (wz (bv_unsigned sp + -64)) <= bv_unsigned sp) by (rewrite ge_sp_minus by lia; lia).
  split; [exact He'|]. exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ _ _ [] [] Hf' Hs' (fun x H => H))).
Qed.

(** 0x17694: free(state), return NULL. *)
Lemma go_free_null : forall (p : ptr) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St)
    (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  go_inv sp tp lo c s m [(p, GZ_STATE_SIZE)] st m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -64) [C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  frm0 fc -> lo <= bv_unsigned sp - stack_of FGzopen -> bv_unsigned sp mod 16 = 0 ->
  implM usegs (gbind gops (gfree gops (Some p)) (fun _ => gret gops None)) st
    (go_Q rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (wz (addr p)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
             s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x284)%Z)) fc None m1 (seg_rom usegs)).
Proof using Hstk_free Hcstk Hfree Hlaws client cstack_of gbind_mbind gret_mret.
  intros p O0 rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 s0 s1 a1 a2 a3
         a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 F fc Henv0 Hinv FR Hfc Hlo Hsp.
  pose proof Hinv as (Henv1 & _).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  pose proof (Hcstk CFree) as HcF.
  assert (Hs64 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply ge_sp_minus; lia).
  assert (Hsp64 : bv_unsigned (wz (bv_unsigned sp + -64)) mod 16 = 0).
  { rewrite Hs64. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  unfold implM. apply impl_from_evt.
  zstep.
  ileave. apply implM_gbind.
  eapply implM_mono.
  { eapply (Hfree [] [] p GZ_STATE_SIZE); [exact Henv1| reflexivity| rewrite Hs64; lia| exact Hsp64| exact Hfc]. }
  intros [] st' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & Ems &
                     Hfc' & Henv2 & Hfr2 & Hkp2 & _).
  subst ms'. cbv beta. apply implM_gret.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x288)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x288)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs64; lia)) as FR2. clear FR.
  pose proof (go_inv_call sp tp lo c s m _ _ st st' m1 m2 Hinv Henv2 Hfr2 ltac:(lia)) as Hinv2.
  zstep. zstep.
  eapply (go_exit None 0); [exact Henv0| exact Hinv2| exact FR2| | reflexivity| exact Hfc'| lia| exact go_open_none].
  split; [reflexivity|]. intros g E. discriminate E.
Qed.

(** Stores inside the state block keep [env] and frame the client. *)
Lemma go_inv_write : forall sp tp lo c s m O st m1 m2 A,
  go_inv sp tp lo c s m O st m1 -> In (A, A + 248) (fp_of addr O) ->
  munch [(A, A + 248)] m1 m2 -> wmono usegs m1 m2 -> mem_inv usegs m2 -> 64 <= bv_unsigned sp ->
  go_inv sp tp lo c s m O st m2.
Proof using Hlaws client.
  intros sp tp lo c s m O st m1 m2 A (He & Hf) Hin MU WM Hmi Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & Lown & _ & _ & _ & _ & Ltrans & Lmono & _).
  assert (MUw : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -64))) :: fp_of addr O) m1 m2).
  { eapply munch_weaken; [|exact MU]. intros x [_ Hx]. pose proof (outside_mem _ _ _ x Hin Hx).
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c st m1 m2 O _ tp lo He MUw WM Hmi) as [He' Hf'].
  assert (Hs : bv_unsigned (wz (bv_unsigned sp + -64)) <= bv_unsigned sp) by (rewrite ge_sp_minus by lia; lia).
  split; [exact He'|]. exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ _ _ [] [] Hf' Hs (fun x H => H))).
Qed.

(** A string in rodata or in the caller's frame survives anything that frames the client. *)
(** The slack after a path's NUL, above [sp], kept by a frame (batch D3). *)
Lemma go_slack_carry : forall P bs m m' (sp : word) c s st,
  (exists sl, bytes_at usegs m (P + zlen bs + 1) sl /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
              /\ (bv_unsigned sp <= P + zlen bs + 1 \/ ro_bytes usegs (P + zlen bs + 1) sl)) ->
  frame c s st m m' sp [] -> mem_inv usegs m' -> str_slack m' P bs.
Proof using Hlaws client env addr ptr.
  intros P bs m m' sp c s st (sl & Hb & H8 & [Hab|Hro]) Hf Hmi.
  - pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
    exists sl. split; [| exact H8]. apply (bytes_at_agree usegs m m' _ _ Hb).
    intros x Hx. eapply Labove; [exact Hf| lia| exact I].
  - exists sl. split; [| exact H8]. destruct Hb as (B0 & B1 & _).
    exact (ro_bytes_at usegs m' _ _ Hmi B0 B1 Hro).
Qed.

Lemma go_str_carry : forall P bs m m' (sp : word) c s st,
  cstr usegs m P bs -> (ro_bytes usegs P (gz_bytes (bs ++ [0])) \/ bv_unsigned sp <= P) ->
  frame c s st m m' sp [] -> mem_inv usegs m' -> cstr usegs m' P bs.
Proof using Hlaws client env addr ptr.
  intros P bs m m' sp c s st Hc Hh Hf Hmi. destruct Hh as [Hro|Hab].
  - exact (ro_cstr_carry m m' P bs Hc Hro Hmi).
  - pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
    destruct Hc as [Hb Hcs]. split; [|exact Hcs]. apply (bytes_at_agree usegs m m' P _ Hb).
    intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

(** gz_open's model after a valid mode, for fd -1, as [GzLib.gz_open] writes it (the direct word, the path copy,
    open, the lseeks, gz_reset); the caller's-fd branch is never taken. *)
Definition go_k_path (path : list Z) (p : ptr) (pm : gzmode) : M St (option G) :=
  let direct := if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 0) then 1 else pm_direct pm in
  gbind gops (gmalloc gops (zlen path + 1)) (fun pp =>
  match pp with
  | None => gbind gops (gfree gops (Some p)) (fun _ => gret gops None)
  | Some q =>
      let oflag := gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm) in
      gbind gops (if -1 =? -1 then c_open gops path oflag 438
                  else
                    gbind gops (if pm_nonblock pm then
                                  gbind gops (gsys_fcntl gops (-1) F_GETFL 0) (fun fl =>
                                  gbind gops (gsys_fcntl gops (-1) F_SETFL
                                                (Z.lor (if sys_failed fl then -1 else fl) O_NONBLOCK)) (fun _ =>
                                  gret gops tt))
                                else gret gops tt) (fun _ =>
                    gbind gops (if pm_cloexec pm then
                                  gbind gops (gsys_fcntl gops (-1) F_GETFD 0) (fun fd0 =>
                                  gbind gops (gsys_fcntl gops (-1) F_SETFD
                                                (Z.lor (if sys_failed fd0 then -1 else fd0) FD_CLOEXEC)) (fun _ =>
                                  gret gops tt))
                                else gret gops tt) (fun _ =>
                    gret gops (inl (-1))))) (fun rfd =>
      match rfd with
      | inr _ => gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None))
      | inl fd' =>
          let g0 : G :=
            mkGz p (mkX 0 0 0) (pm_mode pm) fd' (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None [])
                 direct 0 LOOK 0 0 0 0 (pm_level pm) (pm_strategy pm) 0 0 0 Z_OK None
                 (mkStrm (SrcIn 0) 0 0 0 ZNone) in
          gbind gops (if pm_mode pm =? GZ_APPEND then
                        gbind gops (c_lseek gops fd' 0 SEEK_END) (fun _ => gret gops (set_mode GZ_WRITE g0))
                      else gret gops g0) (fun g1 =>
          gbind gops (if g_mode g1 =? GZ_READ then
                        gbind gops (c_lseek gops fd' 0 SEEK_CUR) (fun r =>
                        gret gops (set_start (match r with inl o => o | inr _ => 0 end) g1))
                      else gret gops g1) (fun g2 =>
          gbind gops (gz_reset gops g2) (fun g3 => gret gops (Some g3))))
      end)
  end).

(** A callee whose action is a pure return, called from machine code. *)
Lemma go_call_mret : forall {A : Type} (pc stk : Z) (O : list (ptr * Z)) (v : A) (K : list (Z * Z))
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

(** The state block across a call that keeps it. *)
Lemma blk_carry : forall O m1 m2 A cs, keeps usegs (fp_of addr O) m1 m2 -> In (A, A + 248) (fp_of addr O) ->
  rw_cells usegs m1 A cs -> cells_size cs = 248%nat -> rw_cells usegs m2 A cs.
Proof using.
  intros O m1 m2 A cs Hk Hin H Hsz. apply (rw_cells_agree usegs m1 m2 A cs H). rewrite Hsz.
  change (Z.of_nat 248) with 248. eapply keeps_agree_iv; [exact Hk| exact Hin| lia| lia].
Qed.

(** gz_reset on a handle with no message (1.4): its gz_error(Z_OK, NULL) frees nothing. *)
Definition reset_pure (g : G) : G :=
  let g1 := set_past 0 (set_have 0 g) in
  let g2 := if g_mode g1 =? GZ_READ then set_junk (-1) (set_how LOOK (set_eof 0 g1)) else set_reset 0 g1 in
  set_ain 0 (set_pos 0 (set_err Z_OK (set_skip14 0 (set_again 0 g2)))).

Lemma go_reset_ok : forall (g : G) (s0 : St) Q ms, g_msg g = None -> evt usegs (Q (Some (reset_pure g)) s0) ms ->
  implM usegs (gbind gops (gz_reset gops g) (fun g3 => gret gops (Some g3))) s0 Q ms.
Proof using gbind_mbind gret_mret.
  intros g s0 Q ms Hm H. apply implM_gbind. unfold gz_reset. cbv zeta. apply implM_gbind.
  unfold gz_error.
  lazymatch goal with |- context [match g_msg ?g' with Some _ => _ | None => _ end] =>
    replace (g_msg g') with (@None (ptr * list Z))
      by (destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ); symmetry; exact Hm)
  end.
  cbv iota. apply implM_gbind. apply implM_gret. apply evt_done. cbv beta zeta iota.
  apply implM_gret. apply evt_done. apply implM_gret. apply evt_done. apply implM_gret. exact H.
Qed.

(** The handle gz_open returns (1.4: junk -1 when reading, 0 when writing). *)
Definition go_g (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z) : G :=
  mkGz p (mkX 0 0 0) md fd (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None []) dir jk LOOK 0 start 0 0 lvl strat
       0 0 0 Z_OK None (mkStrm (SrcIn 0) 0 0 0 ZNone).

Lemma go_open_ok : forall p q path md fd dir jk start lvl strat, md = GZ_READ \/ md = GZ_WRITE ->
  (md = GZ_READ -> (dir = 1 \/ dir = -1) /\ jk = -1) -> 0 <= fd ->
  open_ok (Some (go_g p q path md fd dir jk start lvl strat))
  /\ api_ok (Some (go_g p q path md fd dir jk start lvl strat)).
Proof using.
  intros p q path md fd dir jk start lvl strat Hmd Hdir Hfd.
  split; [split; intros g E; injection E as <-; [exact Hmd| split; reflexivity]|].
  intros g E. injection E as <-.
  unfold src_ok, wr_api, er_api, fresh_ok, msg_ok, out_ok, comp_live, go_g.
  cbn [g_strm s_ain s_src g_size g_mode s_z g_direct g_out b_ptr g_err g_msg g_how g_eof g_x x_have g_want g_fd
       g_junk b_data].
  unfold GZBUFSIZE, LOOK, GZIP, Z_OK, Z_MEM_ERROR, Z_BUF_ERROR, Z_DATA_ERROR, Z_STREAM_ERROR, Z_ERRNO.
  repeat match goal with
         | |- _ /\ _ => split
         | |- _ -> _ => intro
         | |- exists _, _ => first [ (exfalso; lia) | eexists ]   (* P1 (gzrel-nx-cand1): wr_api's src clause *)
         end;
  first [ reflexivity | lia | (exfalso; lia) | solve [constructor] | (left; reflexivity) | (intros p0 bs0 E0'; discriminate E0')
        | (match goal with E : md = GZ_READ |- _ => destruct (Hdir E); lia end) ].
Qed.

Lemma go_dir_range : forall pm, pm_ok pm -> go_dir pm = -1 \/ go_dir pm = 0 \/ go_dir pm = 1.
Proof using.
  intros pm (_ & Hd & _). unfold go_dir. destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 0)); lia.
Qed.

Lemma go_dir_read : forall pm, pm_ok pm -> ~ (pm_mode pm = GZ_READ /\ pm_direct pm = 1) ->
  pm_mode pm = GZ_READ -> go_dir pm = 1 \/ go_dir pm = -1.
Proof using.
  intros pm (_ & Hd & _) Hn Hm. unfold go_dir. rewrite Hm, Z.eqb_refl. cbn [andb].
  destruct (Z.eq_dec (pm_direct pm) 0) as [E|E].
  - rewrite E. left. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) E). lia.
Qed.

(** Runs to the pc [n], deciding literal branches; stores of the zero register as cells. *)
Ltac go_to n :=
  do 80 try (lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 n) _ _ _ _) => fail 0
         | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => if_lit
         | _ => zs0
         end).

(** The model's [if] on a closed condition at the head of a bind, decided. *)
Ltac go_ifb :=
  lazymatch goal with
  | |- implM _ (gbind _ (if ?b then _ else _) _) _ _ _ => let v := eval vm_compute in b in change b with v; cbv iota
  end.

(** An 8-byte run as two 4-byte cells. *)
Lemma go_split8 : forall m A cs k bs, nth_error cs k = Some (CB 8 bs) -> rw_cells usegs m A cs ->
  rw_cells usegs m A (list_repl cs k [C4 (le_bytes_to_word (firstn 4 bs)); C4 (le_bytes_to_word (skipn 4 bs))]).
Proof using zri IS.
  intros m A cs k bs Hk H. pose proof H as [[Hwf _] _].
  pose proof (cells_wf_nth cs k _ Hwf Hk) as L. cbn [cell_wf] in L.
  apply (rw_cells_repl m A cs k (CB 8 bs)); [exact Hk| cbn; tauto| | exact H].
  cbn [cells_bytes cbytes]. rewrite app_nil_r, !le4_le_bytes_to_word by (rewrite ?length_firstn, ?length_skipn; lia).
  apply firstn_skipn.
Qed.

Lemma go_wr_at_split : forall m a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at usegs m a (n1 + n2) -> wr_at usegs m a n1 /\ wr_at usegs m (a + n1) n2.
Proof using.
  intros m a n1 n2 H1 H2. unfold wr_at. intros (Ha & Hb & H). repeat split; try lia.
  - intros i Hi. apply H. lia.
  - intros i Hi. replace (a + n1 + i) with (a + (n1 + i)) by lia. apply H. lia.
Qed.

Lemma go_cells_app : forall m A l1 l2,
  rw_cells usegs m A (l1 ++ l2) -> rw_cells usegs m A l1 /\ rw_cells usegs m (A + Z.of_nat (cells_size l1)) l2.
Proof using.
  intros m A l1 l2. unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  intros (([W1 W2] & BY) & WR).
  rewrite bytes_at_app in BY. destruct BY as [B1 B2]. rewrite (cells_bytes_length l1 W1) in B2.
  apply go_wr_at_split in WR; [| lia| lia]. destruct WR as [R1 R2].
  split; (split; [split|]); assumption.
Qed.

(** A zeroed 8-byte cell as two zeroed 4-byte cells. *)
Lemma go_split8z : forall m A cs k, nth_error cs k = Some (C8 (wz 0)) -> rw_cells usegs m A cs ->
  rw_cells usegs m A (list_repl cs k [C4 (wz 0); C4 (wz 0)]).
Proof using zri IS.
  intros m A cs k Hk H. apply (rw_cells_repl m A cs k (C8 (wz 0))); [exact Hk| cbn; tauto| | exact H].
  apply bytes_eq_unsigned. vm_compute. reflexivity.
Qed.
(** A C4 cell as a 4-byte run. *)
Lemma go_c4_cb : forall m A cs k (w : word), nth_error cs k = Some (C4 w) -> rw_cells usegs m A cs ->
  rw_cells usegs m A (list_repl cs k [CB 4 (le4 w)]).
Proof using.
  intros m A cs k w Hk H. apply (rw_cells_repl m A cs k (C4 w)); [exact Hk| cbn; split; [reflexivity| exact I]| | exact H].
  cbn [cells_bytes cbytes]. apply app_nil_r.
Qed.


(** 0x172ec: [start = lseek(...)], -1 read as 0 (gz_open's [if (state->start == -1) state->start = 0]). *)
Lemma go_start_word : forall (r : Z + Z) (h0 : word),
  match r with inl o => h0 = wz o /\ 0 <= o < 2 ^ 63 | inr _ => h0 = wz (-1) end ->
  wz (Z.land ((Z.b2z ((bv_unsigned h0 + 1) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
             (bv_unsigned h0))
  = wz (match r with inl o => o | inr _ => 0 end).
Proof using.
  intros [o|e] h0 H; cbv beta iota in H |- *.
  - destruct H as [-> Ho]. rewrite unsigned_lit by lia. rewrite (Z.mod_small (o + 1)) by lia.
    replace (o + 1 <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    change ((Z.b2z false + -1) mod 18446744073709551616) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
  - subst h0. apply bv_eq. vm_compute. reflexivity.
Qed.

(** A byte array outside the state block survives stores inside it. *)
Lemma go_u8_carry : forall (m m' : mem) A Q bs, munch [(A, A + 248)] m m' -> u8arr usegs m Q bs ->
  (Q + Z.of_nat (length bs) <= A \/ A + 248 <= Q) -> u8arr usegs m' Q bs.
Proof using.
  intros m m' A Q bs MU H Hd. apply (u8arr_agree usegs m m' Q bs H). intros x Hx. apply MU.
  cbn [outside]. split; [lia| exact I].
Qed.

Lemma go_inv_perm : forall sp tp lo c s m O O' st m1, Permutation O O' -> go_inv sp tp lo c s m O st m1 ->
  go_inv sp tp lo c s m O' st m1.
Proof using Hlaws client addr.
  intros sp tp lo c s m O O' st m1 HP (He & Hf). pose proof Hlaws as (_ & _ & _ & Lperm & _).
  split; [exact (Lperm c st m1 O O' _ tp lo HP He)| exact Hf].
Qed.

(** The returned handle from its state block's cells (the 1.4 head, the z_stream's public part, its 64 private
    bytes), the path copy and the two blocks' bounds.  The cells are as gz_open leaves them: what it wrote given,
    junk / how / start / eof pinned when reading, reset when writing. *)
Lemma go_gzf : forall (st : St) (m : mem) (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z)
    (wnxt winp woutp wjunk whow wstart weof wrst wni wti wno wao wto : word) (b4 b108 b124 q1 q2 j : list byte),
  0 < addr p -> addr p + 248 < 2 ^ 63 -> 0 < addr q -> addr q + (zlen path + 1) < 2 ^ 63 ->
  Forall (fun iv => addr q + (zlen path + 1) <= fst iv \/ snd iv <= addr q) (fp_of addr [(p, GZ_STATE_SIZE)]) ->
  (md = GZ_READ \/ md = GZ_WRITE) -> 0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> 0 <= start < 2 ^ 63 ->
  -1 <= lvl <= 9 -> 0 <= strat <= 4 -> Forall (fun c => 0 < c < 256) path -> zlen path < 32 ->
  (md = GZ_READ -> wjunk = wz (-1) /\ jk = -1 /\ whow = wz LOOK /\ wstart = wz start /\ weof = wz 0) ->
  (md <> GZ_READ -> wrst = wz 0 /\ start = 0 /\ jk = 0) ->
  u8arr usegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells usegs m (addr p)
    [C4 (wz 0); CB 4 b4; C8 wnxt; C8 (wz 0); C4 (wz md); C4 (wz fd); C8 (wz (addr q)); C4 (wz 0); C4 (wz 8192);
     C8 winp; C8 woutp; C4 (wz dir); C4 wjunk; C4 whow; C4 (wz 0); C8 wstart; C4 weof; C4 (wz 0);
     C4 (wz lvl); C4 (wz strat); C4 wrst; CB 4 b108; C8 (wz 0); C4 (wz 0); CB 4 b124; C8 (wz 0);
     C8 wni; C4 (wz 0); CB 4 q1; C8 wti; C8 wno; C4 wao; CB 4 q2; C8 wto; CB 64 j] ->
  gzf st m (addr p) (Some (go_g p q path md fd dir jk start lvl strat)).
Proof using.
  intros st m p q path md fd dir jk start lvl strat wnxt winp woutp wjunk whow wstart weof wrst wni wti wno wao wto
         b4 b108 b124 q1 q2 j Hp0 Hp1 Hq0 Hq1 Hsep Hmd Hfd Hdir Hst Hlvl Hstrat Hch Hpl Hrd Hwr Hq Hc.
  pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf.
  assert (L4 : length b4 = 4%nat) by tauto. assert (L124 : length b124 = 4%nat) by tauto.
  (* junk at 68 and again at 76 as the runs pad0_14 lays *)
  apply (go_c4_cb _ _ _ 12 wjunk) in Hc; [| reflexivity]. cbn [list_repl app] in Hc.
  apply (go_c4_cb _ _ _ 14 (wz 0)) in Hc; [| reflexivity]. cbn [list_repl app] in Hc.
  set (g := go_g p q path md fd dir jk start lvl strat).
  set (pad0 := b4 ++ le4 wjunk ++ le4 (wz 0) ++ b124).
  destruct (pad0_14_4444 g b4 (le4 wjunk) (le4 (wz 0)) b124 L4 eq_refl eq_refl L124) as (E1 & E2 & E3 & E4).
  assert (E2' : firstn 4 (skipn 4 (pad0_14 g pad0)) = le4 wjunk).
  { unfold pad0. rewrite E2. unfold g, go_g. cbn [g_mode g_junk].
    destruct (Z.eq_dec md GZ_READ) as [Er|Er].
    - destruct (Hrd Er) as (-> & -> & _). rewrite Er, Z.eqb_refl. reflexivity.
    - rewrite (proj2 (Z.eqb_neq md GZ_READ) Er). reflexivity. }
  assert (Hc' : rw_cells usegs m (addr p)
     (gz_head 0 (bv_unsigned wnxt) 0 md fd (addr q) 0 GZBUFSIZE (bv_unsigned winp) (bv_unsigned woutp) dir
              (bv_unsigned whow) (bv_unsigned wstart) (bv_unsigned weof) 0 lvl strat
              (bv_unsigned wrst) 0 0 Z_OK 0 (pad0_14 g pad0) b108
      ++ zs_head (bv_unsigned wni) 0 (bv_unsigned wti) (bv_unsigned wno) (bv_unsigned wao) (bv_unsigned wto) q1 q2
      ++ [CB 64 j])).
  { unfold gz_head, zs_head. fold pad0 in E1, E3, E4. rewrite E1, E2', E3, E4. unfold g, go_g. cbn [g_again].
    rewrite !Z_to_bv_bv_unsigned. exact Hc. }
  clear Hc. apply go_cells_app in Hc'. destruct Hc' as [H1 H23]. apply go_cells_app in H23. destruct H23 as [H2 H3].
  rewrite gz_head_size in H2, H3. rewrite zs_head_size in H3. change (Z.of_nat 136) with GZ_OFF_STRM in H2, H3.
  change (Z.of_nat (Z.to_nat ZSTREAM_PUB)) with ZSTREAM_PUB in H3.
  assert (Hd : addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q).
  { inversion Hsep as [|iv W Hiv _ E]. cbn [fst snd] in Hiv. unfold GZ_STATE_SIZE in Hiv. lia. }
  split.
  - split; [reflexivity|].
    exists (bv_unsigned wnxt), (bv_unsigned winp), (bv_unsigned woutp), (bv_unsigned wstart), 0,
           (bv_unsigned wni), (bv_unsigned wno), (bv_unsigned wti), (bv_unsigned wto), (bv_unsigned whow),
           (bv_unsigned weof), 0, (bv_unsigned wrst), (bv_unsigned wao), pad0, b108, q1, q2.
    unfold g in *.
    unfold go_g, gz_fields, gz_mem, gz_zstate, out_live, comp_live, gz_fp, gz_allocs, gz_owned, z_allocs, fp_of.
    cbn [g_x x_have x_pos g_mode g_fd g_path fst snd g_size g_want g_direct g_level g_strategy g_seek g_err g_msg
         msg_addr g_strm s_ain s_z s_src g_start g_how g_eof g_past g_reset g_skip g_in g_out g_self map app].
    split; [exact H1|]. split; [exact H2|].
    split.
    { split; [intros E; lia|]. split; [intros [E _]; lia|]. split; [intros [E _]; lia|].
      split.
      { intros E. destruct (Hrd E) as (_ & _ & -> & -> & ->). rewrite !unsigned_lit by (unfold LOOK; lia).
        repeat split; reflexivity. }
      split; [intros E; destruct (Hwr E) as (-> & _ & _); split; [apply unsigned_lit; lia| reflexivity]|].
      split; [reflexivity|]. split; [intros E; lia|]. split; [intros [E _]; lia|].
      (* P1 + P1d candidate (gzrel-nx-cand1): size 0, SrcIn 0, avail_in 0 *)
      intros _. split; [intros E; lia| intros _; split; reflexivity]. }
    split.
    { split; [intros E; lia|]. split; [intros [E _]; lia|]. split; [intros E; lia|].
      split; [exact Hq|]. intros p0 bs E; discriminate E. }
    split; [exists j; exact H3|].
    cbn [Z.eqb ivs_disjoint map app fst snd]. unfold GZ_STATE_SIZE.
    split.
    { split; [constructor; [cbn [fst snd]; lia| constructor]| split; [constructor| exact I]]. }
    constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor].
  - intros g' E. injection E as <-. unfold g. unfold GZ_STATE_SIZE. split; [|lia].
    unfold gz_ok, go_g, in_int, POS_MAX, out_live, GZBUFSIZE, LOOK, Z_OK.
    cbn [g_x x_have x_next x_pos g_mode g_fd g_path fst snd g_size g_want g_direct g_level g_strategy g_seek g_err
         g_strm s_ain s_nout s_aout g_start g_how g_eof g_past g_reset g_skip g_in g_out b_data g_again].
    assert (Hmd' : - 2 ^ 31 <= md < 2 ^ 31) by (unfold GZ_READ, GZ_WRITE in Hmd; lia).
    repeat split; first [lia | exact Hch | reflexivity | (intros [E _]; lia) | (intros E; lia)].
Qed.

(** From 0x176b4: a valid mode parsed and settled (flags in s4 / s7), the state block cut along its fields; the
    path copied, opened, the lseeks, gz_reset, the return. *)
Lemma go_rest : forall (path : list Z) (P : Z) (p : ptr) (pm : gzmode) (O0 : list (ptr * Z)) (J : go_junk14)
    (rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St)
    (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pm_ok pm -> pm_mode pm <> GZ_NONE -> ~ (pm_mode pm = GZ_READ /\ pm_direct pm = 1) ->
  ~ (pm_mode pm <> GZ_READ /\ pm_direct pm = -1) ->
  zlen path < 32 -> 0 < addr p -> addr p + 248 < 2 ^ 63 -> addr p + 248 <= lo ->
  cstr usegs m P path -> (ro_bytes usegs P (gz_bytes (path ++ [0])) \/ bv_unsigned sp <= P) ->
  (exists sl, bytes_at usegs m (P + zlen path + 1) sl /\ (- (P + zlen path + 1)) mod 8 <= Z.of_nat (length sl)
              /\ (bv_unsigned sp <= P + zlen path + 1 \/ ro_bytes usegs (P + zlen path + 1) sl)) -> 0 < P < 2 ^ 64 ->
  lo <= bv_unsigned sp - stack_of FGzopen -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  env c s m O0 sp tp lo ->
  go_inv sp tp lo c s m [(p, GZ_STATE_SIZE)] st m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -64)
    [C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells usegs m1 (addr p) (go_full14 (pm_mode pm) (go_dir pm) (pm_level pm) (pm_strategy pm) J) ->
  implM usegs (go_k_path path p pm) st (go_Q rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz (-1)) (wz P) (wz (addr p)) a1 a2 a3 a4 a5 a6 a7
             s2 (wz (pm_flags pm)) s4 (wz (if pm_excl pm then 32961 else 32833)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x1e8)%Z)) fc None m1 (seg_rom usegs)).
Proof using Hstk_lseek Hstk_open Hstk_snprintf Hstk_strlen Hstk_free Hstk_malloc Hcstk Hlseek Hopen Hsnprintf1 Hstrlen Hfree Hmalloc Hlaws client cstack_of gbind_mbind gret_mret.
  intros path P p pm O0 J rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 c s st m m1 lo
         ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 t3 t4 t5 t6 F fc
         Hpm Hnone Hrd1 Hwrm Hpl Hp0 Hp1 Hhb HcP HhP Hsl HP Hlo Hsp Hfc Henv Hinv FR Hcells.
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia).
  clear Hst0.
  pose proof (Hcstk CMalloc). pose proof (Hcstk CStrlen). pose proof (Hcstk CSnprintf). pose proof (Hcstk COpen).
  pose proof (Hcstk CLseek). pose proof (Hcstk CFree).
  assert (Hs64 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply ge_sp_minus; lia).
  assert (Hsp64 : bv_unsigned (wz (bv_unsigned sp + -64)) mod 16 = 0).
  { rewrite Hs64. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  pose proof (go_dir_range pm Hpm) as Hdir.
  pose proof (go_dir_read pm Hpm Hrd1) as Hdir_rd.
  pose proof Hinv as (Henv1 & Hfr1). pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (go_str_carry P path m m1 sp c s st HcP HhP Hfr1 Hmi1) as HcP1.
  assert (HinA : In (addr p, addr p + 248) (fp_of addr [(p, GZ_STATE_SIZE)])) by (left; reflexivity).
  unfold go_full14 in Hcells.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep.
  (* strlen(path) *)
  eapply evt_cut.
  { eapply (go_call_mret (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) [(p, GZ_STATE_SIZE)] (zlen path)).
    - exact (Hstrlen [(p, GZ_STATE_SIZE)] P path).
    - exact Henv1.
    - split; [exact HcP1|].
      split; [destruct HhP as [Hro|Hab]; [right; left; exact Hro| right; right; rewrite Hs64; lia]|].
      split; [exact (go_slack_carry P path m m1 sp c s st Hsl Hfr1 Hmi1)| reflexivity].
    - rewrite Hs64. lia.
    - exact Hsp64.
    - exact Hfc. }
  intros ms2 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & Ems &
                     Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  subst ms2 b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x1f4)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x1f4)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  zh_drop_all_tac.
  pose proof (blk_carry _ m1 m2 _ _ Hkp2 HinA Hcells eq_refl) as Hc2. clear Hcells.
  pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs64; lia)) as FR2. clear FR.
  pose proof (go_inv_call sp tp lo c s m _ _ st st m1 m2 Hinv Henv2 Hfr2 ltac:(lia)) as Hinv2.
  clear Henv1 Hfr1 Hinv Hkp2 Henv2 Hfr2.
  zstep. zstep. zstep.
  (* malloc(strlen(path) + 1) *)
  apply evt_done. ileave. unfold go_k_path. cbv zeta. apply implM_gbind. eapply implM_mono.
  { eapply (Hmalloc [(p, GZ_STATE_SIZE)] (zlen path + 1));
      [lia| exact (proj1 Hinv2)| reflexivity| rewrite Hs64; lia| exact Hsp64| exact Hfc2]. }
  intros r st3 ms3 Hpost.
  destruct Hpost as (v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                     Hfc3 & Henv3 & Hfr3 & Hkp3 & HR).
  subst ms3.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x200)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x200)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  zh_drop_all_tac.
  pose proof (blk_carry _ m2 m3 _ _ Hkp3 HinA Hc2 eq_refl) as Hc3. clear Hc2.
  pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr3 FR2 ltac:(rewrite Hs64; lia)) as FR3. clear FR2.
  pose proof (go_inv_call sp tp lo c s m _ _ st st3 m2 m3 Hinv2 Henv3 Hfr3 ltac:(lia)) as Hinv3.
  pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
  clear Hinv2 Henv3 Hfr3.
  pose proof (munch_refl [(addr p, addr p + 248)] m3) as MU. pose proof (wmono_refl usegs m3) as WM.
  destruct r as [q|]; cbv beta iota in Hinv3, HR |- *.
  2: { (* NULL: state->path = NULL, free(state), NULL *)
    subst d0. unfold implM. apply impl_from_evt.
    zs0. zstep. first [if_lit | idtac]. zstep.
    lazymatch goal with Hm : mem_inv usegs ?m4, MU : munch _ m3 ?m4, WM : wmono usegs m3 ?m4 |- _ =>
      pose proof (go_inv_write sp tp lo c s m _ st3 m3 m4 (addr p) Hinv3 HinA MU WM Hm ltac:(lia)) as Hinv4
    end.
    apply evt_done. ileave.
    eapply go_free_null; [exact Henv| exact Hinv4| exact FR3| exact Hfc3| exact Hlo| exact Hsp]. }
  (* the path copy at [q], its pointer stored first *)
  destruct HR as (Ed0 & Hq0 & Hq1 & Hqwr & (bq & Hbql & Hbq) & Hqsep). subst d0. clear Hqwr Hbq.
  unfold implM. apply impl_from_evt.
  zs0. zstep. br K.
  zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with Hm : mem_inv usegs ?m4, MU : munch _ m3 ?m4, WM : wmono usegs m3 ?m4 |- _ =>
    pose proof (go_inv_write sp tp lo c s m _ st3 m3 m4 (addr p) Hinv3 ltac:(right; left; reflexivity) MU WM Hm
                  ltac:(lia)) as Hinv4;
    pose proof (go_str_carry P path m m4 sp c s st3 HcP HhP (proj2 Hinv4) Hm) as HcP4;
    clear MU WM; rename m4 into m4'
  end.
  clear Hinv3.
  (* snprintf(q, len + 1, "%s", path) *)
  eapply evt_cut.
  { eapply (go_call_mret (gzio_callee_pc_u CSnprintf) (cstack_of CSnprintf)
              ([] ++ (q, zlen path + 1) :: [(p, GZ_STATE_SIZE)]) (zlen path)).
    - exact (Hsnprintf1 [] [(p, GZ_STATE_SIZE)] q (zlen path + 1) (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x28f)%Z) P path ltac:(lia) ltac:(lia) ltac:(lia)).
    - exact (proj1 Hinv4).
    - split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
      split; [exact HcP4|].
      split; [destruct HhP as [Hro|Hab]; [right; left; exact Hro| right; right; rewrite Hs64; lia]|].
      split; [exact (go_slack_carry P path m m4' sp c s st3 Hsl (proj2 Hinv4) (Lmi _ _ _ _ _ _ _ (proj1 Hinv4)))| reflexivity].
    - rewrite Hs64. lia.
    - exact Hsp64.
    - exact Hfc3. }
  intros ms5 Hpost.
  destruct Hpost as (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F5 & fc5 & m5 & Ems &
                     Hfc5 & Henv5 & Hfr5 & Hkp5 & He0 & Hqb).
  subst ms5 e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x21c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x21c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  zh_drop_all_tac.
  pose proof (blk_carry _ m4' m5 (addr p) _ Hkp5 ltac:(left; reflexivity) Hc3 eq_refl) as Hc5. clear Hc3.
  pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr5 FR3 ltac:(rewrite Hs64; lia)) as FR5. clear FR3.
  pose proof (go_inv_call sp tp lo c s m _ _ st3 st3 m4' m5 Hinv4 Henv5 Hfr5 ltac:(lia)) as Hinv5.
  pose proof (Lmi _ _ _ _ _ _ _ Henv5) as Hmi5.
  clear Hinv4 Henv5 Hfr5.
  pose proof (keep_intro _ Hqb) as Kqb. clear Hqb.
  (* 0x1726c: fd is -1, so 0x17304: the open flags from the mode, s7 ('x') and s4 ('e', 'N'); open(path, flags, 0666) *)
  zstep. zstep. first [if_lit | idtac].
  destruct pm as [md lvl strat dr cl ex nb].
  unfold pm_ok in Hpm. cbn [pm_mode pm_direct pm_level pm_strategy pm_cloexec pm_excl pm_nonblock] in *.
  destruct Hpm as (Hmd & Hdr & Hlvl & Hstrat).
  assert (Hmd3 : md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND)
    by (destruct Hmd as [Hm|[Hm|[Hm|Hm]]]; [exfalso; exact (Hnone Hm)| left| right; left| right; right]; exact Hm).
  clear Hmd.
  unfold GZ_READ, GZ_WRITE, GZ_APPEND in Hmd3.
  destruct Hmd3 as [-> | [-> | ->]].
  all: go_to (symaddr Symbols.Ubsan.s_open).
  all: apply evt_done; ileave.
  all: change (-1 =? -1) with true; cbv iota.
  all: apply implM_gbind; eapply implM_mono;
       [ eapply (Hopen ((q, zlen path + 1) :: [(p, GZ_STATE_SIZE)]) P path _ cl ex nb);
         [ unfold GZ_READ, GZ_WRITE, GZ_APPEND; lia
         | exact (proj1 Hinv5)
         | split; [exact (go_str_carry P path m m5 sp c s st3 HcP HhP (proj2 Hinv5) Hmi5)|];
           split; [destruct HhP as [Hro|Hab]; [right; left; exact Hro| right; right; rewrite Hs64; lia]|];
           (*         TWIN mgua1 (proposed to rme): open's str_slack,        's UGzOpenP line at this file's
              go_slack_carry (which also takes the later memory's mem_inv) *)
           split; [exact (go_slack_carry P path m m5 sp c s st3 Hsl (proj2 Hinv5) Hmi5)|];
           split; [reflexivity|]; split; [destruct cl, ex, nb; apply bv_eq; vm_compute; reflexivity| reflexivity]
         | rewrite Hs64; lia| exact Hsp64| exact Hfc5 ]
       | ].
  all: intros r st6 ms6 Hpost.
  all: destruct Hpost as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & F6 & fc6 & m6 & Ems &
                          Hfc6 & Henv6 & Hfr6 & Hkp6 & HR6).
  all: subst ms6.
  all: replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x2cc)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x2cc)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  all: zh_drop_all_tac.
  all: pose proof (blk_carry _ m5 m6 (addr p) _ Hkp6 ltac:(right; left; reflexivity) Hc5 eq_refl) as Hc6.
  all: pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr6 FR5 ltac:(rewrite Hs64; lia)) as FR6.
  all: pose proof (go_inv_call sp tp lo c s m _ _ st3 st6 m5 m6 Hinv5 Henv6 Hfr6 ltac:(lia)) as Hinv6.
  all: pose proof (Lmi _ _ _ _ _ _ _ Henv6) as Hmi6.
  all: unfold keep in Kqb.
  all: assert (Hq6 : u8arr usegs m6 (addr q) (gz_bytes (path ++ [0]))) by
         (apply (u8arr_agree usegs m5 m6 (addr q) _ Kqb); eapply keeps_agree_iv; [exact Hkp6| left; reflexivity| cbn; lia|
          cbn [fst snd]; unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia]).
  all: clear Hc5 FR5 Hinv5 Henv6 Hfr6 Kqb.
  all: pose proof (munch_refl [(addr p, addr p + 248)] m6) as MU; pose proof (wmono_refl usegs m6) as WM.
  all: destruct r as [fd|e]; cbv beta iota in HR6 |- *.
  2, 4, 6: (* open failed: the fd (-1) stored, free the path copy, then the state *)
    subst f0; unfold implM; apply impl_from_evt;
    zstep; zstep; zstep; zs0; zstep; first [if_lit | idtac];
    zstep; zstep; zstep; zstep;
    (lazymatch goal with Hi : go_inv _ _ _ _ _ _ _ _ ?mA, Hm : mem_inv usegs ?m7, MU : munch _ ?mA ?m7,
                         WM : wmono usegs ?mA ?m7 |- _ =>
       pose proof (go_inv_write sp tp lo c s m _ st6 mA m7 (addr p) Hi ltac:(right; left; reflexivity) MU WM Hm
                     ltac:(lia)) as Hinv7
     end);
    apply evt_done; ileave; apply implM_gbind; eapply implM_mono;
    [ eapply (Hfree [] [(p, GZ_STATE_SIZE)] q (zlen path + 1));
      [exact (proj1 Hinv7)| reflexivity| rewrite Hs64; lia| exact Hsp64| exact Hfc6]
    | ];
    intros [] st8 ms8 Hpost;
    destruct Hpost as (x0 & x1 & x2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & x3 & x4 & x5 & x6 & F8 & fc8 & m8 & Ems8 &
                       Hfc8 & Henv8 & Hfr8 & Hkp8 & _);
    subst ms8; cbv beta;
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x3fc)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x3fc)%Z)) by (apply bv_eq; vm_compute; reflexivity);
    zh_drop_all_tac;
    (lazymatch goal with FRx : rw_cells usegs _ (bv_unsigned _ + -64) _ |- _ =>
       pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr8 FRx ltac:(rewrite Hs64; lia)) as FR8 end);
    pose proof (go_inv_call sp tp lo c s m _ _ st6 st8 _ m8 Hinv7 Henv8 Hfr8 ltac:(lia)) as Hinv8;
    unfold implM; apply impl_from_evt; zstep; zstep;
    apply evt_done; ileave;
    eapply go_free_null; [exact Henv| exact Hinv8| exact FR8| exact Hfc8| exact Hlo| exact Hsp].
  (* the open succeeded: the fd stored, the mode tested *)
  all: destruct HR6 as (Ef0 & Hfd); subst f0.
  all: pose proof (keep_intro _ Hq6) as Kq6; clear Hq6.
  all: assert (Hdq : addr q + Z.of_nat (length (gz_bytes (path ++ [0]))) <= addr p \/ addr p + 248 <= addr q)
         by (inversion Hqsep as [|iv W Hiv _ E]; cbn [fst snd] in Hiv; unfold GZ_STATE_SIZE in Hiv;
             unfold gz_bytes, zlen in *; rewrite length_map, length_app; cbn [length]; lia).
  all: unfold implM; apply impl_from_evt.
  all: zstep; zstep; zstep; zs0; zstep; br K3.
  (* the fd's store, inside the state block *)
  all: lazymatch goal with Hi : go_inv _ _ _ _ _ _ _ _ ?mA, Hm : mem_inv usegs ?m7, MU : munch _ ?mA ?m7,
                           WM : wmono usegs ?mA ?m7 |- _ =>
         pose proof (go_inv_write sp tp lo c s m _ st6 mA m7 (addr p) Hi ltac:(right; left; reflexivity) MU WM Hm
                       ltac:(lia)) as Hinv7;
         unfold keep in Kq6; pose proof (go_u8_carry mA m7 (addr p) (addr q) _ MU Kq6 Hdq) as Hq7;
         clear Hi MU WM Kq6;
         pose proof (keep_intro _ Hq7) as Kq7; clear Hq7;
         pose proof (munch_refl [(addr p, addr p + 248)] m7) as MU; pose proof (wmono_refl usegs m7) as WM
       end.
  - (* GZ_READ, 0x173d0: lseek(fd, 0, SEEK_CUR) for the start; gz_reset's read stores *)
    go_to (symaddr Symbols.Ubsan.s___lseek).
    apply evt_done; ileave.
    go_ifb. apply implM_gbind, implM_gret, evt_done. cbv beta.
    go_ifb. apply implM_gbind, implM_gbind. eapply implM_mono.
    { eapply (Hlseek ((q, zlen path + 1) :: [(p, GZ_STATE_SIZE)]) fd 0 SEEK_CUR ltac:(unfold in_int; lia)
                ltac:(unfold SEEK_CUR; lia) ltac:(lia));
        [ exact (proj1 Hinv7)
        | split; [rewrite gzw_wz; reflexivity|]; split; [rewrite gzw_wz; reflexivity| reflexivity]
        | rewrite Hs64; lia| exact Hsp64| exact Hfc6 ]. }
    intros r st7 ms7 Hpost.
    destruct Hpost as (z0 & z1 & z2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & z3 & z4 & z5 & z6 & F7 & fc7 & m8 & Ems &
                       Hfc7 & Henv7 & Hfr7 & Hkp7 & HR7).
    subst ms7.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x354)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x354)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    pose proof (blk_carry _ _ m8 (addr p) _ Hkp7 ltac:(right; left; reflexivity) Hc6 eq_refl) as Hc7.
    pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr7 FR6 ltac:(rewrite Hs64; lia)) as FR7.
    pose proof (go_inv_call sp tp lo c s m _ _ st6 st7 _ m8 Hinv7 Henv7 Hfr7 ltac:(lia)) as Hinv8.
    pose proof (Lmi _ _ _ _ _ _ _ Henv7) as Hmi8.
    unfold keep in Kq7.
    assert (Hq8 : u8arr usegs m8 (addr q) (gz_bytes (path ++ [0]))) by
      (apply (u8arr_agree usegs _ m8 (addr q) _ Kq7); eapply keeps_agree_iv; [exact Hkp7| left; reflexivity| cbn; lia|
       cbn [fst snd]; unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia]).
    clear Hc6 FR6 Hinv7 Henv7 Hfr7 Kq7 Hkp7 MU WM.
    pose proof (keep_intro _ Hq8) as Kq8; clear Hq8.
    pose proof (munch_refl [(addr p, addr p + 248)] m8) as MU8; pose proof (wmono_refl usegs m8) as WM8.
    cbv beta. apply implM_gret, evt_done. cbv beta.
    apply go_reset_ok; [reflexivity|].
    change (reset_pure _) with (go_g p q path 7247 fd (go_dir (mkMode 7247 lvl strat dr cl ex nb)) (-1)
                                  (match r with inl o => o | inr _ => 0 end) lvl strat).
    go_to (symaddr (Symbols.Ubsan.s_gz_open + 0x3c4)%Z).
    lazymatch goal with Hi : go_inv _ _ _ _ _ _ _ _ ?mA, Hm : mem_inv usegs ?m9, MU : munch _ ?mA ?m9,
                        WM : wmono usegs ?mA ?m9 |- _ =>
      pose proof (go_inv_write sp tp lo c s m _ st7 mA m9 (addr p) Hi ltac:(right; left; reflexivity) MU WM Hm
                    ltac:(lia)) as Hinv9;
      unfold keep in Kq8; pose proof (go_u8_carry mA m9 (addr p) (addr q) _ MU Kq8 Hdq) as Hq9
    end.
    pose proof (go_inv_perm sp tp lo c s m _ [(p, GZ_STATE_SIZE); (q, zlen path + 1)] st7 _ (perm_swap _ _ _) Hinv9)
      as Hinv10.
    eapply (go_exit _ (addr p)); [exact Henv| exact Hinv10| exact FR7| | reflexivity| exact Hfc7| lia
      | apply go_open_ok; [left; reflexivity| intros _; split; [exact (Hdir_rd eq_refl)| reflexivity]| lia]].
    eapply (go_gzf st7 _ p q path 7247 fd (go_dir (mkMode 7247 lvl strat dr cl ex nb)) (-1)
              (match r with inl o => o | inr _ => 0 end) lvl strat);
      [lia| lia| lia| lia| exact Hqsep| left; reflexivity| lia| exact Hdir
      | destruct r; cbv beta iota in HR7 |- *; lia| lia| lia| exact (proj2 HcP)| lia
      | intros _; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [exact (go_start_word r h0 HR7)
                                                                                         | reflexivity]]]]
      | intros E; exfalso; exact (E eq_refl)
      | exact Hq9| exact Hc7].
  - (* GZ_WRITE, 0x17388: gz_reset's write stores *)
    go_to (symaddr (Symbols.Ubsan.s_gz_open + 0x318)%Z).
    apply evt_done; ileave.
    go_ifb. apply implM_gbind, implM_gret, evt_done. cbv beta.
    go_ifb. apply implM_gbind, implM_gret, evt_done. cbv beta.
    apply go_reset_ok; [reflexivity|].
    change (reset_pure _) with (go_g p q path 31153 fd (go_dir (mkMode 31153 lvl strat dr cl ex nb)) 0 0 lvl strat).
    go_to (symaddr (Symbols.Ubsan.s_gz_open + 0x3c4)%Z).
    lazymatch goal with Hi : go_inv _ _ _ _ _ _ _ _ ?mA, Hm : mem_inv usegs ?m9, MU : munch _ ?mA ?m9,
                        WM : wmono usegs ?mA ?m9 |- _ =>
      pose proof (go_inv_write sp tp lo c s m _ st6 mA m9 (addr p) Hi ltac:(right; left; reflexivity) MU WM Hm
                    ltac:(lia)) as Hinv9;
      unfold keep in Kq7; pose proof (go_u8_carry mA m9 (addr p) (addr q) _ MU Kq7 Hdq) as Hq9
    end.
    pose proof (go_inv_perm sp tp lo c s m _ [(p, GZ_STATE_SIZE); (q, zlen path + 1)] st6 _ (perm_swap _ _ _) Hinv9)
      as Hinv10.
    eapply (go_exit _ (addr p)); [exact Henv| exact Hinv10| exact FR6| | reflexivity| exact Hfc6| lia
      | apply go_open_ok; [right; reflexivity| intros E; exfalso; unfold GZ_READ in E; lia| lia]].
    eapply (go_gzf st6 _ p q path 31153 fd (go_dir (mkMode 31153 lvl strat dr cl ex nb)) 0 0 lvl strat);
      [lia| lia| lia| lia| exact Hqsep| right; reflexivity| lia| exact Hdir| lia| lia| lia| exact (proj2 HcP)| lia
      | intros E; exfalso; unfold GZ_READ in E; lia| intros _; split; [reflexivity| split; reflexivity]
      | exact Hq9| exact Hc6].
  - (* GZ_APPEND, 0x17370: lseek(fd, 0, SEEK_END), mode := GZ_WRITE, gz_reset's write stores *)
    go_to (symaddr Symbols.Ubsan.s___lseek).
    apply evt_done; ileave.
    go_ifb. apply implM_gbind, implM_gbind. eapply implM_mono.
    { eapply (Hlseek ((q, zlen path + 1) :: [(p, GZ_STATE_SIZE)]) fd 0 SEEK_END ltac:(unfold in_int; lia)
                ltac:(unfold SEEK_END; lia) ltac:(lia));
        [ exact (proj1 Hinv7)
        | split; [rewrite gzw_wz; reflexivity|]; split; [rewrite gzw_wz; reflexivity| reflexivity]
        | rewrite Hs64; lia| exact Hsp64| exact Hfc6 ]. }
    intros r st7 ms7 Hpost.
    destruct Hpost as (z0 & z1 & z2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & z3 & z4 & z5 & z6 & F7 & fc7 & m8 & Ems &
                       Hfc7 & Henv7 & Hfr7 & Hkp7 & _).
    subst ms7.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x308)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x308)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    pose proof (blk_carry _ _ m8 (addr p) _ Hkp7 ltac:(right; left; reflexivity) Hc6 eq_refl) as Hc7.
    pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr7 FR6 ltac:(rewrite Hs64; lia)) as FR7.
    pose proof (go_inv_call sp tp lo c s m _ _ st6 st7 _ m8 Hinv7 Henv7 Hfr7 ltac:(lia)) as Hinv8.
    pose proof (Lmi _ _ _ _ _ _ _ Henv7) as Hmi8.
    unfold keep in Kq7.
    assert (Hq8 : u8arr usegs m8 (addr q) (gz_bytes (path ++ [0]))) by
      (apply (u8arr_agree usegs _ m8 (addr q) _ Kq7); eapply keeps_agree_iv; [exact Hkp7| left; reflexivity| cbn; lia|
       cbn [fst snd]; unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia]).
    clear Hc6 FR6 Hinv7 Henv7 Hfr7 Kq7 Hkp7 MU WM.
    pose proof (keep_intro _ Hq8) as Kq8; clear Hq8.
    pose proof (munch_refl [(addr p, addr p + 248)] m8) as MU8; pose proof (wmono_refl usegs m8) as WM8.
    cbv beta. apply implM_gret, evt_done. cbv beta.
    go_ifb. apply implM_gbind, implM_gret, evt_done. cbv beta.
    apply go_reset_ok; [reflexivity|].
    change (reset_pure _) with (go_g p q path 31153 fd (go_dir (mkMode 1 lvl strat dr cl ex nb)) 0 0 lvl strat).
    go_to (symaddr (Symbols.Ubsan.s_gz_open + 0x3c4)%Z).
    lazymatch goal with Hi : go_inv _ _ _ _ _ _ _ _ ?mA, Hm : mem_inv usegs ?m9, MU : munch _ ?mA ?m9,
                        WM : wmono usegs ?mA ?m9 |- _ =>
      pose proof (go_inv_write sp tp lo c s m _ st7 mA m9 (addr p) Hi ltac:(right; left; reflexivity) MU WM Hm
                    ltac:(lia)) as Hinv9;
      unfold keep in Kq8; pose proof (go_u8_carry mA m9 (addr p) (addr q) _ MU Kq8 Hdq) as Hq9
    end.
    pose proof (go_inv_perm sp tp lo c s m _ [(p, GZ_STATE_SIZE); (q, zlen path + 1)] st7 _ (perm_swap _ _ _) Hinv9)
      as Hinv10.
    eapply (go_exit _ (addr p)); [exact Henv| exact Hinv10| exact FR7| | reflexivity| exact Hfc7| lia
      | apply go_open_ok; [right; reflexivity| intros E; exfalso; unfold GZ_READ in E; lia| lia]].
    eapply (go_gzf st7 _ p q path 31153 fd (go_dir (mkMode 1 lvl strat dr cl ex nb)) 0 0 lvl strat);
      [lia| lia| lia| lia| exact Hqsep| right; reflexivity| lia| exact Hdir| lia| lia| lia| exact (proj2 HcP)| lia
      | intros E; exfalso; unfold GZ_READ in E; lia| intros _; split; [reflexivity| split; reflexivity]
      | exact Hq9| exact Hc7].
Qed.

(** Runs to the path copy at 0x176b4 or the free at 0x17750, deciding the branches on the parsed mode. *)
Ltac go_run2 :=
  do 80 try ((let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_gz_open + 0x1e8)%Z) in let symaddr_p2 := constr:(symaddr (Symbols.Ubsan.s_gz_open + 0x284)%Z) in lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail 0
         | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) => fail 0
         | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [if_lit | let K := fresh "K" in br K]
         | _ => zstep
         end)).

(** The model's head [if]s on closed conditions, decided. *)
Ltac go_dec :=
  repeat lazymatch goal with
         | |- implM _ (if ?b then _ else _) _ _ _ => let v := eval vm_compute in b in change b with v; cbv iota
         end.

(** The block cut along the 1.4 fields, at [usegs]. *)
Lemma go_cells_full14u : forall m A md dir lvl strat j0 j1 j2 j3 j4 j4b j5,
  rw_cells usegs m A [CB 24 j0; C4 (Z_to_bv 64 md); CB 12 j1; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); CB 16 j2;
                      C4 (Z_to_bv 64 dir); CB 28 j3; C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); CB 16 j4;
                      C4 (Z_to_bv 64 0); CB 4 j4b; C8 (Z_to_bv 64 0); CB 112 j5] ->
  exists J, rw_cells usegs m A (go_full14 md dir lvl strat J).
Proof using.
  intros m A md dir lvl strat j0 j1 j2 j3 j4 j4b j5 H.
  apply (go_shape_at _ _ _ 14 112 j5 [S8; S4; SB 4; S8; S8; S4; SB 4; S8; SB 64]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 10 16 j4 [S4; SB 4; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 7 28 j3 [S4; S4; S4; S8; S4; S4]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 5 16 j2 [S8; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 2 12 j1 [S4; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 0 24 j0 [S4; SB 4; S8; S8]) in H; try reflexivity.
  cbn [list_repl app mk_cells shp_size] in H.
  eapply (ex_intro _ (mkGJ14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)). unfold go_full14. exact H.
Qed.

Definition go_sh14u : list shp := [SB 24; S4; SB 12; S8; SB 16; S4; SB 28; S8; SB 16; S4; SB 4; S8; SB 112].

Theorem gzopen_ok_ro_u :
  gzopen_stmt_ro_u gops stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof using Hstk_lseek Hstk_open Hstk_snprintf Hstk_strlen Hstk_free Hstk_malloc Hcstk Hlseek Hopen Hsnprintf1 Hstrlen Hfree Hmalloc Hheap Hlaws client Halign cstack_of gbind_mbind gret_mret.
  unfold gzopen_stmt_ro_u, call_contract. intros path mode P Mo Hpl Hml.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (HcP & HhP & Hsl & HcM & HhM & Ea0 & Ea1). subst a0 a1.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & Lown & Lpush & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  pose proof (Hcstk CMalloc) as HcMa.
  assert (Hs64 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply ge_sp_minus; lia).
  assert (Hsp64 : bv_unsigned (wz (bv_unsigned sp + -64)) mod 16 = 0).
  { rewrite Hs64. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (HP : 0 < P < 2 ^ 64).
  { destruct HcP as [(Ha & Hl & _) _]. unfold gz_bytes in Hl. rewrite length_map, length_app in Hl. cbn [length] in Hl.
    destruct HhP as [Hro|Hab]; [pose proof (ro_nz P _ Hro ltac:(unfold gz_bytes; destruct path; cbn; discriminate))|]; lia. }
  (* the mode pointer is not NULL either (UBSan checks it before its first byte) *)
  assert (HMo : 0 < Mo < 2 ^ 64).
  { destruct HcM as [(Ha & Hl & _) _]. unfold gz_bytes in Hl. rewrite length_map, length_app in Hl. cbn [length] in Hl.
    destruct HhM as [Hro|Hab]; [pose proof (ro_nz Mo _ Hro ltac:(unfold gz_bytes; destruct mode; cbn; discriminate))|]; lia. }
  pose proof (keep_intro _ HcP) as KcP. pose proof (keep_intro _ HcM) as KcM. clear HcP HcM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gzio_pc_u, gzopen, gz_open.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep.
  carve_frame 64%nat Hst.
  apply (rw_cells_shape _ _ 64 junk [S8; S8; S8; S8; S8; S8; S8; S8]) in FR; [| reflexivity].
  cbn [mk_cells shp_size] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br K.
  zstep. zstep. br K0.
  zstep. zstep. zstep.
  (* malloc(248) *)
  lazymatch goal with Hm : mem_inv usegs ?m1, MU : munch _ m ?m1, WM : wmono usegs m ?m1 |- _ =>
    pose proof (Lpush c s m m1 [] sp (wz (bv_unsigned sp + -64)) tp lo Henv ltac:(rewrite Hs64; lia) MU WM Hm)
      as Henv1;
    destruct (Lown c s m m1 [] sp tp lo Henv MU WM Hm) as [_ Hfr1];
    rename m1 into m1'
  end.
  ileave. apply implM_gbind. eapply implM_mono.
  { eapply (Hmalloc [] GZ_STATE_SIZE); [unfold GZ_STATE_SIZE; lia| exact Henv1| reflexivity| rewrite Hs64; lia| exact Hsp64
                                       | exact Hfc]. }
  intros r st1 ms1 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m2 & Ems &
                     Hfc1 & Henv2 & Hfr2 & Hkp2 & HR).
  subst ms1.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x44)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_open + 0x44)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  zh_drop_all_tac.
  pose proof (go_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs64; lia)) as FR2. clear FR. rename FR2 into FR.
  pose proof (go_inv_call sp tp lo c s m _ _ s st1 m1' m2 (conj Henv1 Hfr1) Henv2 Hfr2 ltac:(lia)) as Hinv2.
  clear Henv1 Hfr1 Henv2 Hfr2 Hkp2 MU WM.
  destruct r as [p|]; cbv beta iota in HR |- *.
  2: { (* NULL: return NULL *)
    subst b0. apply implM_gret. zstep. first [if_lit | idtac].
    eapply (go_exit None 0); [exact Henv| exact Hinv2| exact FR| | reflexivity| exact Hfc1| lia| exact go_open_none].
    split; [reflexivity|]. intros g E. discriminate E. }
  destruct HR as (Eb0 & Hp0 & Hp1 & Hwr & (bs & Hbl & Hbs) & _). subst b0.
  assert (Hblk : rw_cells usegs m2 (addr p) [CB 248 bs]).
  { split; [split; [split; [cbn [cell_wf]; unfold GZ_STATE_SIZE in Hbl; lia| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact Hbs]| exact Hwr]. }
  clear Hwr Hbs.
  apply (rw_cells_shape m2 (addr p) 248 bs go_sh14u) in Hblk; [|reflexivity].
  cbn [mk_cells go_sh14u shp_size] in Hblk.
  (* the block's alignment, which UBSan checks right after malloc *)
  pose proof (Halign _ _ _ _ _ _ _ (proj1 Hinv2)) as Hal.
  cbn [fp_of map fst snd] in Hal. apply Forall_inv in Hal. cbn [fst] in Hal.
  remember (addr p) as A eqn:EA.
  unfold GZ_STATE_SIZE in Hp1.
  pose proof (Lmi _ _ _ _ _ _ _ (proj1 Hinv2)) as Hmi2.
  pose proof (Hheap _ _ _ _ _ _ _ (proj1 Hinv2)) as Hhb.
  cbn [fp_of map fst snd] in Hhb. apply Forall_inv in Hhb. cbn [fst snd] in Hhb. rewrite <- EA in Hhb.
  unfold GZ_STATE_SIZE in Hhb.
  pose proof (munch_refl [(A, A + 248)] m2) as MU. pose proof (wmono_refl usegs m2) as WM.
  unfold implM. apply impl_from_evt.
  zstep. br K2.
  zstep. zstep. let K := fresh "K" in brf K; [utrap_close K| clear K].
  go_to (symaddr (Symbols.Ubsan.s_gz_open + 0x78)%Z).
  lazymatch goal with Hm : mem_inv usegs ?m3, MU : munch _ m2 ?m3, WM : wmono usegs m2 ?m3 |- _ =>
    pose proof (go_inv_write sp tp lo c s m _ st1 m2 m3 A Hinv2 ltac:(left; rewrite EA; reflexivity) MU WM Hm
                  ltac:(lia)) as Hinv3;
    unfold keep in KcM;
    pose proof (go_str_carry Mo mode m m3 sp c s st1 KcM HhM (proj2 Hinv3) Hm) as HcM3;
    clear MU WM; rename m3 into m3'
  end.
  clear Hinv2.
  destruct mode as [|ch rest].
  - (* "": GZ_NONE *)
    destruct HcM3 as [Hb3 _]. cbn [gz_bytes app map] in Hb3.
    pose proof (u8ro_read usegs m3' Mo _ 0 _ (wz Mo) Hb3 eq_refl ltac:(lia)
                  ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RD.
    go_to (symaddr (Symbols.Ubsan.s_gz_open + 0x284)%Z).
    apply evt_done. ileave.
    cbn [parse_mode pm_mode mode0 GZ_NONE Z.eqb].
    subst A.
    eapply go_free_null; [exact Henv| exact Hinv3| exact FR| exact Hfc1| exact Hlo| exact Hsp].
  - destruct HcM3 as [Hb3 Hf3]. apply Forall_cons_iff in Hf3. destruct Hf3 as [Hch Hr].
    cbn [gz_bytes app map] in Hb3.
    pose proof (u8ro_read usegs m3' Mo _ 0 _ (wz Mo) Hb3 eq_refl ltac:(lia)
                  ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RD.
    zstep. zstep. zstep. brf K3.
    { exfalso. rewrite ?(u8_lit ch) in K3 by lia. lia. }
    (* 0x170f0: the loop's registers *)
    go_to (symaddr (Symbols.Ubsan.s_gz_open + 0xc4)%Z).
    (* the block as the loop sees it *)
    apply (rw_cells_repl _ _ _ 3 (C8 (wz 35184372088832)) [C4 (wz 0); C4 (wz 8192)]) in Hblk;
      [| reflexivity | exact (conj I (conj I I)) | apply bytes_eq_unsigned; vm_compute; reflexivity].
    cbn [list_repl app] in Hblk.
    apply (rw_cells_repl _ _ _ 8 (C8 (wz 4294967295)) [C4 (wz (-1)); C4 (wz 0)]) in Hblk;
      [| reflexivity | exact (conj I (conj I I)) | apply bytes_eq_unsigned; vm_compute; reflexivity].
    cbn [list_repl app] in Hblk.
    apply (proj1 (bytes_at_app usegs m3' Mo [Z_to_bv 8 ch] _)) in Hb3. destruct Hb3 as [_ Hb4].
    cbn [length Z.of_nat Pos.of_succ_nat] in Hb4.
    pose proof (Hcstk CMalloc).
    rewrite (u8_lit ch ltac:(lia)).
    eapply evt_cut.
    { eapply (go_loop_u rest ch mode0); [lia| exact Hr| lia| lia| lia| exact Hb4| | exact Hblk| eassumption].
      destruct HhM as [Hro|Hab]; [right; cbn [gz_bytes app map ro_bytes] in Hro; exact (proj2 Hro)| left; right; lia]. }
    intros ms4 Hpost. unfold go_loop_post_u in Hpost.
    destruct (parse_mode (ch :: rest) mode0) as [pm|] eqn:Epm.
    2: { (* a '+': free, NULL *)
      destruct Hpost as (p'' & s2' & s5' & s6' & m4 & -> & MU4 & WM4 & MI4).
      pose proof (go_inv_write sp tp lo c s m _ st1 m3' m4 A Hinv3 ltac:(left; rewrite EA; reflexivity)
                    ltac:(eapply munch_weaken; [|exact MU4]; intros x [Hx _]; cbn [outside]; split; [lia| exact I])
                    WM4 MI4 ltac:(lia)) as Hinv4.
      assert (FR4 := rw_cells_agree usegs m3' m4 _ _ FR
                       (munch_agree1 m3' m4 A (bv_unsigned sp + -64) 64 MU4 ltac:(lia))).
      apply evt_done. ileave. unfold go_ms_u. subst A.
      eapply go_free_null; [exact Henv| exact Hinv4| exact FR4| exact Hfc1| exact Hlo| exact Hsp]. }
    destruct Hpost as (s2' & s5' & s6' & m4 & -> & Hc4 & MU4 & WM4 & MI4).
    pose proof (go_inv_write sp tp lo c s m _ st1 m3' m4 A Hinv3 ltac:(left; rewrite EA; reflexivity)
                  ltac:(eapply munch_weaken; [|exact MU4]; intros x [Hx _]; cbn [outside]; split; [lia| exact I])
                  WM4 MI4 ltac:(lia)) as Hinv4.
    assert (FR4 := rw_cells_agree usegs m3' m4 _ _ FR
                     (munch_agree1 m3' m4 A (bv_unsigned sp + -64) 64 MU4 ltac:(lia))).
    clear FR Hinv3 Hblk MU4 WM4. rename FR4 into FR.
    pose proof (parse_mode_ok _ _ _ Epm pm_ok_mode0) as Hpm. clear Epm.
    unfold keep in KcP.
    (* 0x171e8: excl, the mode checks, a read's direct *)
    destruct pm as [md lvl strat dr cl ex nb].
    pose proof Hpm as Hpm'. unfold pm_ok in Hpm'. cbn [pm_mode pm_direct pm_level pm_strategy] in Hpm'.
    destruct Hpm' as (Hmd & Hdr & Hlvl & Hstrat).
    unfold go_ms_u. cbn [pm_mode pm_direct pm_level pm_strategy pm_excl b2z].
    unfold go_cells in Hc4. cbn [pm_mode pm_direct pm_level pm_strategy] in Hc4.
    pose proof (munch_refl [(A, A + 248)] m4) as MU5. pose proof (wmono_refl usegs m4) as WM5.
    unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND in Hmd.
    destruct ex; destruct Hmd as [->|[->|[->| ->]]]; destruct Hdr as [->|[->| ->]]; cbn [b2z]; go_run2.
    all: lazymatch goal with Hi : go_inv _ _ _ _ _ _ _ _ ?mA, Hm : mem_inv usegs ?m5, MU : munch _ ?mA ?m5,
                             WM : wmono usegs ?mA ?m5 |- _ =>
           pose proof (go_inv_write sp tp lo c s m _ st1 mA m5 A Hi ltac:(left; rewrite EA; reflexivity) MU WM Hm
                         ltac:(lia)) as Hinv5
         end.
    all: apply evt_done; ileave; subst A; cbn [pm_mode pm_direct]; go_dec.
    all: first
           [ eapply go_free_null; [exact Henv| exact Hinv5| exact FR| exact Hfc1| exact Hlo| exact Hsp]
           | apply go_cells_full14u in Hc4; destruct Hc4 as [J HcJ];
             lazymatch type of Hpm with pm_ok ?pm0 => eapply (go_rest path P p pm0 _ J) end;
             [ exact Hpm| cbn [pm_mode]; unfold GZ_NONE; lia
             | cbn [pm_mode pm_direct]; unfold GZ_READ; lia
             | cbn [pm_mode pm_direct]; unfold GZ_READ; lia
             | exact Hpl| lia| lia| lia| exact KcP| exact HhP| exact Hsl| exact HP| exact Hlo| exact Hsp| exact Hfc1
             | exact Henv
             | exact Hinv5| exact FR
             | exact HcJ ] ].
Qed.

End GzOpenU.
