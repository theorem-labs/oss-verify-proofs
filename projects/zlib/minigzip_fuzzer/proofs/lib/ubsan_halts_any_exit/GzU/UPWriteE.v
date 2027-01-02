(** * GzU.UPWriteE — gz_write with lps's write answers on minigzip's UBSan image MU, zlib 1.4 (          ,
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      2026-11-13): GzP.GzWriteE (the plain 1.4 text, c5aa2d9d) on MU's image ([usegs], [gzio_pc_u]), with MU's
      gz_write (0x17234, 147 instructions against plain's 119): a 64-byte frame saving ra and s0 .. s6, [len] = 0
      tested before the state's alignment check, a copy loop with six UBSan checks (next_in + avail_in and in + have
      for wrap and NULL, x.pos + copy signed, buf + copy wrap and NULL, s6 = buf + copy across the loop's gz_comp),
      and one more check in the large write's round (x.pos + n signed).  The 1.3.1 UBSan port GzU.UPWriteE
      (3957d2df) gave the check closures.  Its 1.4 statements are GzP.GzWriteE's.  The plain text's header follows.
    GzP.GzWriteE — gz_write with lps's write answers on gzio_fuzzer's image, zlib 1.4 (GzP.GzWriteP's 1.4 walk
      with [GzContractsE.gz_comp_stmtE1] / [gz_zero_stmtE] / [gz_init_stmtE]: a failed gz_init, gz_zero or pending
      gz_comp makes gz_write return 0; a failed gz_comp in the copy loop or the direct loop returns the bytes taken
      when the write was a blocked one ([again]), else 0, through the epilogue; gz_write_stmtE, 1.4 text)

    gz_write (gzwrite.c 1.4, at 0x16eb4): nothing for [len] = 0; gz_init when nothing is allocated yet; a pending
    skip's zeros (gz_zero, when [skip] is not 0); then a small write ([len] < [size]) copied into [in] after the
    pending input (musl's memcpy), compressing whenever [in] fills, or a large one handed to gz_comp straight from
    the caller's buffer (one round: [len] < 2^31, below UINT_MAX; [x.pos] moved by what gz_comp consumed, and
    [next_in] back at [in] afterwards, on success and on failure alike).  The callees by their statements:
    [GzContractsE.gz_init_stmtE] (from [GzContracts.gz_init_stmt], GzInitE) / [gz_comp_stmtE1] / [gz_zero_stmtE]
    (proved: GzInit, GzCompE, GzZeroE; a write can fail) and [memcpy_cspec], a section hypothesis for the instance
    (its bridge: GzFP/P/F_memcpy's [memcpy_spec]); the caller's world by [GzEnvLaws.env_laws]; the caller's
    buffer lies above [sp], and everything the gz layer owns below the stack ([GzEnvLaws.law_heap_below]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzCallees
     GzEnvLaws GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzInit GzComp GzZFrame GzInitE GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage UTrap UCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
(* the U twins of GzP.GzComp's psegs lemmas: imported last (S3, 01:43Z) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UGzComp.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* the plain text's [ileave] (GzP/GzInit) at [usegs] (the 1.3.1 UPWriteE's) *)
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

(** The walk's arithmetic facts hidden from lia while a slow stretch is stepped (GzU/UGzZeroE's [zhide], S3): a lia
    that FAILS in a round's full context takes minutes, and the stepper's range search fails on every value whose
    range is not provable. [zhide a b c d] wraps in [zkeep] every arithmetic hypothesis naming none of [a] .. [d];
    [unfold zkeep in *] gives all back. *)
Definition zkeep (P : Prop) : Prop := P.
Lemma zkeep_intro : forall P : Prop, P -> zkeep P.
Proof. intros P H. exact H. Qed.

Local Ltac zhide_one H P :=
  lazymatch P with
  | zkeep _ => fail
  | keep _ => fail
  | (_ <= _)%Z => apply zkeep_intro in H
  | (_ < _)%Z => apply zkeep_intro in H
  | (_ >= _)%Z => apply zkeep_intro in H
  | (_ > _)%Z => apply zkeep_intro in H
  | @eq Z _ _ => apply zkeep_intro in H
  | not (@eq Z _ _) => apply zkeep_intro in H
  | _ /\ _ => apply zkeep_intro in H
  | _ \/ _ => apply zkeep_intro in H
  | ?A -> _ => lazymatch type of A with Prop => apply zkeep_intro in H end
  end.
Local Ltac zhide a b c d :=
  repeat match goal with H : ?P |- _ =>
    lazymatch P with context [a] => fail | context [b] => fail | context [c] => fail | context [d] => fail | _ => idtac end;
    zhide_one H P
  end.

(* UBSan's wrap / NULL checks, as GzU/URAvail closes them (the 1.3.1 UPWriteE's) *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K]; try clear K.
(*           [ubrx] that tries the trap close on the FIRST branch goal only (in full context: zkeep unfolded there),
   and leaves the second (live) goal alone instead of failing a lia in it; one goal: as [ubrx]. *)
Local Ltac ubrx1 := let K := fresh "K" in
  first [ brf K; [ try (unfold zkeep in *; first [utrap_close K | utrap_cmp K]) | idtac ]
        | brf K; try first [utrap_close K | utrap_cmp K] ];
  try clear K.
(*           the same with the trap on the SECOND branch goal (one site, measured) *)
Local Ltac ubrx2 := let K := fresh "K" in
  first [ brf K; [ idtac | try (unfold zkeep in *; first [utrap_close K | utrap_cmp K]) ]
        | brf K; try first [utrap_close K | utrap_cmp K] ];
  try clear K.

Section Write.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
(* MU: the state's alignment check (UBSan) closes by GzEnvLaws' owned-block alignment (the 1.3.1 UPWriteE's) *)
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
(**       lps refuses an n-byte write on fd ([GzCalleesE.wr_refused]). *)
Variable wr_refused : St -> Z -> Z -> Prop.

(* memcpy: GzU/UCallees' [memcpy_cspec] (the plain text's local one at [usegs] / [gzio_callee_pc_u]) *)
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hinit : gz_init_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hcomp : gz_comp_stmtE1 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                     iblocks env frame wr_ok wr_refused.
Hypothesis Hzero : gz_zero_stmtE usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                     iblocks env frame wr_ok.
Hypothesis Hmemcpy : memcpy_cspec cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hstk_init : 64 + stack_of FGz_init <= stack_of FGz_write.
Hypothesis Hstk_comp : 64 + stack_of FGz_comp <= stack_of FGz_write.
Hypothesis Hstk_zero : 64 + stack_of FGz_zero <= stack_of FGz_write.
Hypothesis Hstk_memcpy : 64 + cstack_of CMemcpy <= stack_of FGz_write.
Hypothesis Hzrd_keep : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law usegs addr zri iblocks.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hheap : law_heap_below addr env.

(** What gz_write keeps of its entry handle [g] in the current one [gh], [d] of its bytes in: the direct flag,
    the position not lowered, the position used grown by at most [d], no caller buffer pending and room after
    the input, and the pending input from the start of [in] if it was so at entry. *)
Definition wk (g gh : G) (d : Z) : Prop :=
  g_direct gh = g_direct g /\ x_pos (g_x g) <= x_pos (g_x gh) /\ gz_used gh <= gz_used g + d
  /\ src_ok gh /\ room_ok gh
  /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) -> s_ain (g_strm gh) <> 0 -> in_off gh = 0)
  (* P1c: w_back's two appended clauses *)
  /\ (src_in g -> src_in gh) /\ (size_want g -> size_want gh).

(** gz_write's frame (entry [sp], ra and s0..s5 saved) and the handle [gh] in state [st] and memory [mm], the
    caller's buffer still there: what holds at every point of its body between calls. *)
Definition winv (ra sp tp s0 s1 s2 s3 s4 s5 s6 : word) (c : Cl) (s : St) (m : mem) (lo file Bf : Z) (buf : list Z)
    (g : G) (d : Z) (gh : G) (st : St) (mm : mem) : Prop :=
  wk g gh d
  /\ env c st mm (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo
  /\ frame c s st m mm sp []
  /\ rw_cells usegs mm (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm file gh /\ gz_ok gh
  /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh
  /\ bytes_at usegs mm Bf (gz_bytes buf).

(** After a failed call (zlib 1.4): what is left of [winv]: the frame, the handle at the full relation (every
    gz_comp here is at Z_NO_FLUSH, so the stream stays live: [GzContractsE.comp_fin]'s left side), its fields and
    invariants, and of [wk] all but the [in_off] clause (a failed gz_comp may leave input pending past [in]'s
    start). *)
Definition winve (ra sp tp s0 s1 s2 s3 s4 s5 s6 : word) (c : Cl) (s : St) (m : mem) (lo file : Z) (g : G) (d : Z)
    (gh : G) (st : St) (mm : mem) : Prop :=
  (g_direct gh = g_direct g /\ x_pos (g_x g) <= x_pos (g_x gh) /\ gz_used gh <= gz_used g + d
   /\ src_ok gh /\ room_ok gh /\ (src_in g -> src_in gh) /\ (size_want g -> size_want gh))
  /\ env c st mm (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo
  /\ frame c s st m mm sp []
  /\ rw_cells usegs mm (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm file gh /\ gz_ok gh
  /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh.

(** zlib 1.4: the head's [again] word (pad0's bytes [8,12), offset 76) as the model fills it ([GzRel.pad0_14]). *)
Lemma pad0_14_again : forall (g : G) p, (16 <= length p)%nat -> firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g)).
Proof.
  intros g p L.
  do 16 (destruct p as [|? p]; [cbn in L; lia|]).
  unfold pad0_14. destruct (g_mode g =? GZ_READ); reflexivity.
Qed.

(** Four bytes known as a word, as a word cell (so a 4-byte load hits a cell of its width); the converse of
    [GzHead14.rw_cells_c4_cb4]. *)
Lemma rw_cells_cb4_c4 : forall m A pre (w : word) post,
  rw_cells usegs m A (pre ++ CB 4 (le4 w) :: post) -> rw_cells usegs m A (pre ++ C4 w :: post).
Proof.
  intros m A pre w post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [first [exact I| reflexivity| cbn; tauto]| exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

(** ... at the [k]-th cell of a list. *)
Lemma rw_cb4_c4_at : forall m A cs k (w : word), nth_error cs k = Some (CB 4 (le4 w)) ->
  rw_cells usegs m A cs -> rw_cells usegs m A (firstn k cs ++ C4 w :: skipn (S k) cs).
Proof.
  intros m A cs k w Hk H.
  destruct (nth_error_split cs k (CB 4 (le4 w)) Hk) as (l1 & l2 & E & L). subst cs k.
  replace (firstn (length l1) (l1 ++ CB 4 (le4 w) :: l2)) with l1
    by (rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
  replace (skipn (S (length l1)) (l1 ++ CB 4 (le4 w) :: l2)) with l2.
  - exact (rw_cells_cb4_c4 m A l1 w l2 H).
  - rewrite skipn_app, skipn_all2 by lia. replace (S (length l1) - length l1)%nat with 1%nat by lia.
    reflexivity.
Qed.

(** ... and back ([GzHead14.rw_cells_c4_cb4] at the [k]-th cell). *)
Lemma rw_c4_cb4_at : forall m A cs k (w : word), nth_error cs k = Some (C4 w) ->
  rw_cells usegs m A cs -> rw_cells usegs m A (firstn k cs ++ CB 4 (le4 w) :: skipn (S k) cs).
Proof.
  intros m A cs k w Hk H.
  destruct (nth_error_split cs k (C4 w) Hk) as (l1 & l2 & E & L). subst cs k.
  replace (firstn (length l1) (l1 ++ C4 w :: l2)) with l1
    by (rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
  replace (skipn (S (length l1)) (l1 ++ C4 w :: l2)) with l2.
  - exact (rw_cells_c4_cb4 usegs m A l1 w l2 H).
  - rewrite skipn_app, skipn_all2 by lia. replace (S (length l1) - length l1)%nat with 1%nat by lia.
    reflexivity.
Qed.

(** zlib 1.4's [return state->again ? n : 0], compiled as [(seqz(again) - 1) & n] on 64-bit words (0x17b84 ..
    0x16f90), for a C int [again] and [0 <= n < 2^64]. *)
Lemma land_sel2 : forall a x : Z, - 2 ^ 31 <= a < 2 ^ 31 -> 0 <= x < 2 ^ 64 ->
  Z.land ((Z.b2z (a mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616) x
  = if negb (a =? 0) then x else 0.
Proof.
  intros a x Ha Hx.
  destruct (Z.eqb_spec a 0) as [E|E]; cbn [negb].
  - subst a. replace ((Z.b2z (0 mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616) with 0
      by reflexivity.
    apply Z.land_0_l.
  - assert (Hm : 1 <= a mod 18446744073709551616).
    { destruct (Z_lt_le_dec a 0) as [N|N].
      - replace (a mod 18446744073709551616) with (a + 18446744073709551616)
          by (apply Z.mod_unique with (q := -1); lia). lia.
      - rewrite Z.mod_small by lia. lia. }
    rewrite (proj2 (Z.ltb_ge _ _) Hm).
    replace ((Z.b2z false + -1) mod 18446744073709551616) with (Z.ones 64) by reflexivity.
    rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

(* the steps from a call's return to the epilogue at [pc] (an error return) *)
Local Ltac to_epi pc :=
  do 8 (try lazymatch goal with
            | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
            | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => if_lit
            | _ => zstep
            end).

Lemma wr_ok_src : forall (g : G) v, gz_ok g -> gz_ok (set_src v g).
Proof. intros g v H. unfold gz_ok in *. destruct g; cbn in *. exact H. Qed.

(** A copy round's handle: [in]'s bytes replaced (as many), [avail_in] and [x.pos] moved. *)
Lemma wr_ok_cp : forall (g : G) l a p, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> 0 <= a < 2 ^ 32 ->
  - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p (set_ain a (set_inb l g))).
Proof. intros g l a p H Hl Ha Hp. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. rewrite Hl. intuition lia. Qed.

(** The direct round's handle: the caller's buffer pending, [avail_in] and [x.pos] moved. *)
Lemma wr_ok_dir : forall (g : G) v a p, gz_ok g -> 0 <= a < 2 ^ 32 -> - POS_MAX <= p <= POS_MAX ->
  gz_ok (set_pos p (set_ain a (set_src v g))).
Proof. intros g v a p H Ha Hp. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

(** [avail_in] set; [x.pos] set. *)
Lemma wr_ok_ain : forall (g : G) a, gz_ok g -> 0 <= a < 2 ^ 32 -> gz_ok (set_ain a g).
Proof. intros g a H Ha. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

Lemma wr_ok_pos : forall (g : G) p, gz_ok g -> - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p g).
Proof. intros g p H Hp. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

(** With gz_ok's seek law, the position used is [x.pos + skip]. *)
Lemma wr_used_ok : forall (g : G), gz_ok g -> gz_used g = x_pos (g_x g) + g_skip g.
Proof.
  intros g H. unfold gz_used. rewrite (gz_ok_seek g H).
  destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn; lia.
Qed.

(* REPLAY CURE (      , 2026-11-12; the lead's 18:02Z step 3; S1's text, two lines): [gz_write_okE]'s proof asserts
   a fact that quantifies over a result type ([CALLC], below).  Written `(B : Type)` inside the proof, that sort
   brings a universe level local to the proof term, and the replay kit keeps such a proof as source ("unsupported:
   universe level"; the replayed text then costs the proof's source time, 4,600 s here).  [callc_ty] is that `Type`
   as a Definition: the level belongs to this sentence, which a replay keeps verbatim, and the proof term names a
   constant.  Measured on a 20-line probe (ZZT/TyProbeA kept=1, ZZT/TyProbeB kept=0) and as GzP/GzWriteP's.  No
   statement changes. *)
Definition callc_ty := Type.

Theorem gz_write_okE :
  gz_write_stmtE usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof.
  unfold gz_write_stmtE, gz_contract, call_contract.
  intros g file Bf len buf Hlen Ebl Hbr Hmode Hroom Hfresh Hmsgok Houtok Hsrc Hrm.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([Hf Ha0] & Hbf & Ha1 & Ha2 & HspB & Hwr & HB0 & HB1) Hlo Hsp Hfc.
  subst a0 a1 a2. unfold gzio_pc_u.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (Hstk_nn FGz_init) as Hsi. pose proof (Hstk_nn FGz_comp) as Hsc. pose proof (Hstk_nn FGz_zero) as Hsz0.
  pose proof (Hcstk CMemcpy) as Hsm.
  assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) <= bv_unsigned sp)
    by (rewrite sp_minus by lia; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi.
  pose (WI := winv ra sp tp s0 s1 s2 s3 s4 s5 s6 c s m lo file Bf buf g).
  pose (Q := gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r0 : G * Z => owned dblocks iblocks (Some (fst r0)))
               (fun r0 s0' m0' a0' => (snd r0 = len -> res_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks
                                                         iblocks file r0 s0' m0' a0' /\ w_back g (fst r0)
                                                       /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) ->
                                                           s_ain (g_strm (fst r0)) <> 0 -> in_off (fst r0) = 0))
                                      /\ (snd r0 <> len ->
                                            res_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file
                                              r0 s0' m0' a0'
                                            /\ err_set (g_err (fst r0)) /\ w_back g (fst r0)
                                            /\ (snd r0 <> 0 -> g_again (fst r0) <> 0)
                                            /\ (g_again (fst r0) = 0 \/ g_size (fst r0) = 0)
                                            /\ ((g_size (fst r0) <> 0 -> g_seek (fst r0) = 0) \/ g_seek (fst r0) = g_seek g))
                                      /\ g_mode (fst r0) = g_mode g /\ g_fd (fst r0) = g_fd g
                                      /\ gz_used (fst r0) <= gz_used g + len
                                      /\ 0 <= snd r0 <= len /\ g_direct (fst r0) = g_direct g
                                      /\ x_pos (g_x g) <= x_pos (g_x (fst r0)))).
  pose (WE := winve ra sp tp s0 s1 s2 s3 s4 s5 s6 c s m lo file g).
  assert (WIE : forall d gh st mm, WI d gh st mm -> WE d gh st mm).
  { intros d gh st mm ((E1 & E2 & E3 & E4 & E5 & _ & E7 & E8) & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11
                       & H12 & _).
    split; [exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E7 E8))))))|].
    split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
    split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
    split; [exact H8|]. split; [exact H9|]. split; [exact H10|]. split; [exact H11| exact H12]. }
  (* the epilogue at 0x17b94: a0 = s0, the saved registers back, the frame popped; [len] with [winv] (success), or
     less with err set (and [again] set when not 0) *)
  assert (EPI : forall gh st mm d r (w0 ra' t0' t1' t2' s1' s2' s3' s4' s5' s6' a0' a1' a2' a3' a4' a5' a6' a7'
                                      t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     WE d gh st mm -> frm0 fc' -> 0 <= d <= len -> 0 <= r <= len ->
     (r = len -> WI d gh st mm) ->
     (r <> len -> err_set (g_err gh) /\ (r <> 0 -> g_again gh <> 0) /\ (g_again gh = 0 \/ g_size gh = 0)
                  /\ ((g_size gh <> 0 -> g_seek gh = 0) \/ g_seek gh = g_seek g)) ->
     w0 = Z_to_bv 64 r ->
     evt usegs (Q (gh, r) st)
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' w0 s1' a0' a1' a2' a3' a4' a5'
                a6' a7' s2' s3' s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x21c)%Z)) fc' None mm (seg_rom usegs))).
  { intros gh st mm d r w0 ra' t0' t1' t2' s1' s2' s3' s4' s5' s6' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
           F' fc' Hwe Hfc' Hd Hr HWI Herr0 Ew0.
    subst w0.
    destruct Hwe as ((Edir & Ep & Eu & Hsr & Hrr & Hsin & Hswt) & Henv' & Hfr' & FR' & Efile & Efd & Emode'
                     & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    do 11 zstep.
    apply evt_done. unfold Q, gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc'|].
    split.
    { cbn [fst]. eapply (Lpop c st mm _ sp (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo s m _ Henv' Henv Hspm).
      rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR') as Hs'. cbn in Hs'.
      change (Z.of_nat 64) with 64 in Hs'.
      replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hs' by lia. exact Hs'. }
    split; [exact Hfr'|].
    split; [apply keeps_nil|].
    cbn [fst snd].
    split.
    { intros Er. split.
      { unfold res_w, res_int. cbn [fst snd].
        split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
        split.
        - split; [exact Efile| exact Hrel'].
        - intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
      split; [unfold w_back; split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [intros _ _; split; assumption| split; [exact Hsin| exact Hswt]]]]|].
      destruct (HWI Er) as ((_ & _ & _ & _ & _ & Hfl & _) & _). exact Hfl. }
    split.
    { intros Er. split.
      { unfold res_w, res_int. cbn [fst snd].
        split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
        split.
        - split; [exact Efile| exact Hrel'].
        - intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
      split; [exact (proj1 (Herr0 Er))|].
      split; [unfold w_back; split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [intros _ _; split; assumption| split; [exact Hsin| exact Hswt]]]]|].
      exact (proj2 (Herr0 Er)). }
    split; [rewrite Emode', Hmode; reflexivity|]. split; [exact Efd|].
    split; [lia|]. split; [exact Hr|]. split; [exact Edir| exact Ep]. }
  (* a gz_comp(state, Z_NO_FLUSH) call from the body with the buffers allocated and the pending input in [in],
     back at [rpc]: 0 with nothing pending ([winv]), or -1 (a write failed) with err set ([winve]) *)
  assert (CALLC : forall gh st mm d (rpc : Z) (B : callc_ty) (Qb : B -> St -> machine_state -> Prop) (K : G * Z -> M St B)
                         (t0' t1' t2' s0' s2' s3' s4' s5' s6' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     WI d gh st mm -> frm0 fc' -> s_ain (g_strm gh) < 2 ^ 31 -> g_size gh <> 0 ->
     (forall g3 r st1 m1 (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word)
             (F'' : bvmap 5 word) (fc'' : bv 32),
        WE d g3 st1 m1 -> frm0 fc'' -> (r = 0 \/ r = -1) -> g_size g3 = g_size gh ->
        (r = 0 -> WI d g3 st1 m1 /\ s_ain (g_strm g3) = 0) -> (r = -1 -> err_set (g_err g3)) ->
        (r = -1 -> g_again g3 = 0 \/ g_size g3 = 0) -> g_seek g3 = g_seek gh ->
        implM usegs (K (g3, r)) st1 Qb
          (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0'' t1'' t2'' s0' (Z_to_bv 64 file)
                   (gzw r) a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2' s3' s4' s5' s6' s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'')
              F'' (ret_pc (Z_to_bv 64 rpc)) fc'' None m1 (seg_rom usegs))) ->
     implM usegs (mbind (gz_comp gops gfuel gh Z_NO_FLUSH) K) st Qb
       (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' s0' (Z_to_bv 64 file)
                (Z_to_bv 64 file) (Z_to_bv 64 0) a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7 s8 s9 s10 s11
                t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr Symbols.Ubsan.s_gz_comp)) fc' None mm (seg_rom usegs))).
  { intros gh st mm d rpc B Qb K t0' t1' t2' s0' s2' s3' s4' s5' s6' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc'
           Hwi Hfc' Hain Hsz Hcont.
    pose proof Hwi as (Hwk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    eapply implM_bind.
    { pose proof (Hcomp gh file 0) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
      eapply HC.
      - unfold Z_BLOCK. lia.
      - exact Emode'.
      - exact Hfresh'.
      - exact Hmsg'.
      - exact Houtk'.
      - exact Hain.
      - exact Henv'.
      - split.
        { split; [split; [split; [exact Efile| exact Hrel']|]| reflexivity].
          intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
        split; [rewrite gzw_wz; reflexivity|].
        split; [rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr' Hwr)|].
        intros bs off ua Esrc Ha. destruct (Hsr Ha) as [o Eo]. rewrite Eo in Esrc. discriminate Esrc.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc'. }
    intros [g3 r] st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms1. cbn [fst snd] in Henv1, HR1.
    destruct HR1 as (Hok0 & Hokm & Eseek1 & Hwb & Eu1 & Hr & Esz & Ep1 & Hain1 & Edir1 & _ & _ & _ & Hag1).
    (* the handle at the full relation either way: res_w at 0; at -1 comp_fin's left side (Z_NO_FLUSH) *)
    assert (HX : e0 = gzw r /\ file = addr (g_self g3)
                 /\ gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m1 file g3
                 /\ gz_ok g3 /\ fresh_ok g3 /\ msg_ok g3 /\ out_ok g3).
    { destruct Hr as [Er|Er].
      - destruct (Hok0 Er) as ([Eax Hgzfx] & Hfreshx & Hmsgx & Houtkx).
        pose proof Hgzfx as [[Hfilex Hrelx] Hokx]. destruct (Hokx g3 eq_refl) as [Hgokx _].
        split; [exact Eax|]. split; [exact Hfilex|]. split; [exact Hrelx|].
        split; [exact Hgokx|]. split; [exact Hfreshx|]. split; [exact Hmsgx| exact Houtkx].
      - destruct (Hokm Er) as (([Eax Hgzfx] & Hfreshx & Hmsgx & Houtkx) & _ & Hfinx).
        pose proof Hgzfx as [[Hfilex _] Hokx]. destruct (Hokx g3 eq_refl) as [Hgokx _].
        assert (Hrelx : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m1 file g3).
        { unfold comp_fin in Hfinx. cbn [fst] in Hfinx.
          destruct Hfinx as [[[_ Hrz] _]| [Ef _]]; [exact Hrz| unfold Z_FINISH in Ef; discriminate Ef]. }
        split; [exact Eax|]. split; [exact Hfilex|]. split; [exact Hrelx|].
        split; [exact Hgokx|]. split; [exact Hfreshx|]. split; [exact Hmsgx| exact Houtkx]. }
    destruct HX as (Ea0 & Hfile1 & Hrel1 & Hgok1 & Hfresh1 & Hmsg1 & Houtk1).
    subst e0.
    destruct Hwb as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hsw3).
    destruct (Hsr3 Hsr Hrr) as [Hs3 Hr3].
    assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mm m1 _ _ FR'). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))) as Hfr01.
    apply Hcont; [| exact Hfc1| exact Hr| exact (Esz Hsz)| | intros Er; exact (proj1 (proj2 (Hokm Er)))| exact Hag1| exact Eseek1].
    - split.
      { split; [rewrite Edir1; exact Edir|]. split; [rewrite Ep1; exact Ep|]. split; [rewrite Eu1; exact Eu|].
        split; [exact Hs3| split; [exact Hr3| split; [intros Hi; exact (Hsi3 (Hsin Hi))| intros Hw; exact (Hsw3 (Hswt Hw))]]]. }
      split; [exact Henv1|]. split; [exact Hfr01|]. split; [exact FR1|].
      split; [exact Hfile1|]. split; [rewrite Efd3; exact Efd|]. split; [rewrite Emd3; exact Emode'|].
      split; [exact Hrel1|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1| exact Houtk1].
    - intros Er. split; [| exact (Hain1 Er)].
      split.
      { split; [rewrite Edir1; exact Edir|]. split; [rewrite Ep1; exact Ep|]. split; [rewrite Eu1; exact Eu|].
        split; [exact Hs3| split; [exact Hr3| split; [intros _ E; exfalso; exact (E (Hain1 Er))|
          split; [intros Hi; exact (Hsi3 (Hsin Hi))| intros Hw; exact (Hsw3 (Hswt Hw))]]]]. }
      split; [exact Henv1|]. split; [exact Hfr01|]. split; [exact FR1|].
      split; [exact Hfile1|]. split; [rewrite Efd3; exact Efd|]. split; [rewrite Emd3; exact Emode'|].
      split; [exact Hrel1|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|].
      split; [exact Houtk1|].
      apply (bytes_at_agree usegs mm m1 _ _ Hbf'). intros x Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
  (* the state block lies outside gz_write's frame *)
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss_all. cbn [owned gz_allocs] in Hss_all.
  pose proof Hss_all as Hssep. cbn [fp_of map] in Hssep.
  apply Forall_inv in Hssep. cbn [fst snd] in Hssep. rewrite <- Hfile in Hssep. unfold GZ_STATE_SIZE in Hssep.
  (* ... and below the stack, so below the caller's buffer *)
  pose proof (Hheap _ _ _ _ _ _ _ Henv) as Hhb. cbn [owned gz_allocs fp_of map] in Hhb.
  apply Forall_inv in Hhb. cbn [fst snd] in Hhb. rewrite <- Hfile in Hhb. unfold GZ_STATE_SIZE in Hhb.
  pose proof (Hstk_nn FGz_write) as Hsw.
  assert (HroomG : gz_used g + len <= POS_MAX) by (exact (Hroom g eq_refl)).
  (* the copy loop's results, as gz_write returns them *)
  pose (QW := fun (x : G * option Z) (st' : St) (ms' : machine_state) =>
                Q (fst x, match snd x with
                          | None => len
                          | Some lft => if negb (g_again (fst x) =? 0) then len - lft else 0
                          end) st' ms').
  (* the copy loop at 0x172b0: [d] bytes in, [len - d] left in s4; s2 = buf + d, s5 = -1; s6 the caller's s6 on
     the first round, buf + d after a round (MU keeps buf + copy in s6 across the round's gz_comp) *)
  assert (COPY : forall n gh st mm d (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s6' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     WI d gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 <= d < len -> len < g_size gh -> g_seek gh = 0 ->
     implM usegs (gz_wbuf_loop gops gfuel n gh (skipn (Z.to_nat d) buf) (len - d)) st QW
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (Bf + d)) s3' (Z_to_bv 64 (len - d)) (Z_to_bv 64 (-1))
                s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x7c)%Z)) fc' None mm (seg_rom usegs))).
  { induction n as [|n IH]; intros gh st mm d ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s6' t3' t4' t5' t6'
           F' fc' Hwi Hfc' Hsz Hd Hls Hsk.
    { cbn [gz_wbuf_loop]. rewrite gunr_munr. apply implM_unr. }
    pose proof Hwi as (Hwk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    assert (Hxu : x_pos (g_x gh) <= gz_used g + d).
    { pose proof Eu as E. unfold gz_used in E at 1. destruct (g_seek gh =? 0); lia. }
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbn [gz_wbuf_loop].
    set (g1 := if s_ain (g_strm gh) =? 0 then set_src (SrcIn 0) gh else gh).
    assert (Hsk1 : g_seek g1 = 0) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); exact Hsk).
    pose proof Hfields as Hfields0.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (F1 Hsz) as (pin & Epin & Einp).
    assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
    assert (Hin_r : 0 < inp /\ inp + 2 * g_size gh < 2 ^ 63).
    { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in R.
      cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
      rewrite <- Einp, Hdl in R. lia. }
    unfold implM. apply impl_from_evt.
    zstep. rewrite zx32_wz by lia. zstep.
    match goal with |- evt _ ?P _ => set (PR := P) end.
    (* both arms meet at 0x172d8: next_in + avail_in in a0, next_in in a1 *)
    assert (JN : forall mm1 (a0v a1v : word),
        WI d g1 st mm1 -> s_src (g_strm g1) = SrcIn (in_off g1) -> 0 <= in_off g1 ->
        in_off g1 + s_ain (g_strm g1) <= g_size gh ->
        bytes_at usegs mm1 (file + 136) (le8 (Z_to_bv 64 (inp + in_off g1))) ->
        a0v = Z_to_bv 64 (inp + in_off g1 + s_ain (g_strm g1)) -> a1v = Z_to_bv 64 (inp + in_off g1) ->
        evt usegs PR
          (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                   a0v a1v a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (Bf + d)) s3' (Z_to_bv 64 (len - d))
                   (Z_to_bv 64 (-1)) s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
              F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0xa4)%Z)) fc' None mm1 (seg_rom usegs))).
    { intros mm1 a0v a1v Hwi1 Esrc1 Hoff1 Hroom1 Hnicell Ea0 Ea1. subst a0v a1v. subst PR.
      pose proof Hwi1 as (Hwk1 & Henv1 & Hfr1 & FR1 & Efile1 & Efd1 & Emode1 & Hrel1 & Hok1 & Hfresh1 & Hmsg1
                          & Houtk1 & Hbf1).
      assert (Esz1 : g_size g1 = g_size gh) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
      assert (Ein1 : g_in g1 = g_in gh) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
      assert (Ea_1 : s_ain (g_strm g1) = s_ain (g_strm gh)) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
      assert (Ep_1 : x_pos (g_x g1) = x_pos (g_x gh)) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1
                          & ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
      assert (Einp1 : inp1 = inp).
      { destruct Hfields1 as (G1 & _). destruct (G1 ltac:(rewrite Esz1; exact Hsz)) as (p & Epp & Ei).
        rewrite Ein1, Epin in Epp. inversion Epp; subst p. rewrite Ei, Einp. reflexivity. }
      subst inp1.
      clear Hhead Hzs.
      pose proof (Hain) as Hain_.
      rewrite <- Ea_1 in Hain_.
      set (have := in_off g1 + s_ain (g_strm g1)) in *.
      assert (Hhv : 0 <= have <= g_size gh) by (unfold have; lia).
      (* next_in + avail_in is not NULL ... *)
      zstep. zstep. zstep. zstep. ubrx1.
      zstep. zstep.
      replace (inp + in_off g1 + s_ain (g_strm g1) - inp) with have by (unfold have; lia).
      zstep. zstep. rewrite (Z.mod_small have 4294967296) by lia.
      (* ... nor is in + have, nor does it wrap *)
      zstep. zstep. ubrx1.
      zstep. zstep. zstep. zstep. ubrx1.
      zstep. rewrite Esz1, sx32_wz by lia. zstep. rewrite (swrap32_id (g_size gh - have)) by lia.
      zstep. zstep. rewrite (Z.mod_small (g_size gh - have) 4294967296) by lia.
      zstep.
      set (copy := (g_size gh - have) `min` (len - d)) in *.
      assert (Hcp : 0 <= copy <= len - d /\ copy <= g_size gh - have).
      { unfold copy. destruct (Z.min_spec (g_size gh - have) (len - d)) as [[E1 E2]|[E1 E2]]; rewrite E2; lia. }
      match goal with |- evt _ ?P _ => set (PR2 := P) end.
      (* both arms of [copy = min(size - have, len)] meet at 0x1732c with in + have in a0, copy in s3 *)
      assert (JN2 : forall (a1v a2v a3v s3v : word), s3v = Z_to_bv 64 copy ->
                    evt usegs PR2
                      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len)
                               (Z_to_bv 64 file) (Z_to_bv 64 (have + inp)) a1v a2v a3v a4' a5' a6' a7'
                               (Z_to_bv 64 (Bf + d)) s3v (Z_to_bv 64 (len - d)) (Z_to_bv 64 (-1)) s6' s7 s8 s9 s10 s11
                               t3' t4' t5' t6')
                          F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0xf8)%Z)) fc' None mm1 (seg_rom usegs))).
      { intros a1v a2v a3v s3v Es3v. subst s3v PR2.
        (* next_in's cell holds in + offset *)
        assert (Eni1 : Z_to_bv 64 ni1 = Z_to_bv 64 (inp + in_off g1)).
        { apply (le8_bytes_unique mm1 (file + 136)); [| exact Hnicell].
          pose proof (rw_cells_bytes_at usegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. exact (proj1 Hb). }
        rewrite Eni1 in Hzs1.
        (* [in] split around [have, have + copy) *)
        set (bs := lsub (skipn (Z.to_nat d) buf) 0 copy) in *.
        assert (Ebs : zlen bs = copy).
        { unfold bs, lsub, zlen. rewrite length_firstn, !length_skipn. change (Z.to_nat 0) with 0%nat.
          pose proof Ebl as Ebl'. unfold zlen in Ebl'. lia. }
        set (data := b_data (g_in g1)) in *.
        assert (Edata : zlen data = 2 * g_size gh) by (unfold data; rewrite Ein1; exact Hdl).
        pose proof Hmem1 as Hm1. destruct Hm1 as (Hin1 & _). specialize (Hin1 ltac:(rewrite Esz1; exact Hsz)).
        fold data in Hin1.
        rewrite <- (firstn_skipn (Z.to_nat have) data) in Hin1.
        unfold gz_bytes in Hin1. rewrite map_app in Hin1. apply u8arr_app in Hin1. destruct Hin1 as [HinA HinR].
        rewrite length_map, length_firstn in HinR.
        replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat have) (length data))) with (inp + have) in HinR
          by (unfold zlen in Edata; lia).
        rewrite <- (firstn_skipn (Z.to_nat copy) (skipn (Z.to_nat have) data)) in HinR.
        rewrite map_app in HinR. apply u8arr_app in HinR. destruct HinR as [HinB HinC].
        rewrite length_map, length_firstn, length_skipn in HinC.
        replace (inp + have + Z.of_nat (Init.Nat.min (Z.to_nat copy) (length data - Z.to_nat have)))
          with (inp + have + copy) in HinC by (unfold zlen in Edata; lia).
        set (old := map (Z_to_bv 8) (firstn (Z.to_nat copy) (skipn (Z.to_nat have) data))) in *.
        assert (Eold : Z.of_nat (length old) = zlen bs).
        { rewrite Ebs. unfold old. rewrite length_map, length_firstn, length_skipn. unfold zlen in Edata. lia. }
        (* everything the gz layer owns lies below the stack, so below the caller's buffer *)
        pose proof (Hheap _ _ _ _ _ _ _ Henv1) as Hhb1.
        change (owned dblocks iblocks (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1) in Hhb1.
        rewrite (zf_owned_split _ _ g1 pin ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Epin)) in Hhb1.
        cbn [fp_of map fst snd] in Hhb1. apply Forall_inv_tail in Hhb1. apply Forall_inv in Hhb1. cbn [fst snd] in Hhb1.
        fold data in Hhb1. rewrite <- Einp in Hhb1.
        zstep. zstep. zstep. ileave.
        (* memcpy(in + have, buf + d, copy): no step of the model *)
        lazymatch goal with |- implM _ ?Mo _ _ _ => refine (implM_pure tt (fun _ => Mo) st QW _ _) end.
        pose proof Henv1 as HenvM.
        change (owned dblocks iblocks (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1) in HenvM.
        rewrite (zf_owned_split _ _ g1 pin ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Epin)) in HenvM.
        fold data in HenvM.
        eapply implM_bind.
        { pose proof (Hmemcpy [(g_self g1, GZ_STATE_SIZE)] (zf_rest dblocks iblocks g1) pin (zlen data) have (Bf + d)
                        bs old ltac:(lia) ltac:(rewrite Ebs; lia) Eold) as HM.
          unfold call_contract in HM. cbn [gzio_callee_pc_u] in HM.
          eapply HM.
          - exact HenvM.
          - split; [rewrite <- Einp; f_equal; lia|]. split; [reflexivity|]. split; [rewrite Ebs; reflexivity|].
            split; [lia|]. split; [rewrite Edata; lia|].
            split; [rewrite <- Einp; exact HinB|].
            split; [exact (bytes_at_lsub mm1 Bf buf d copy Hbf1 ltac:(lia) ltac:(lia) ltac:(rewrite Ebl; lia))|].
            right. rewrite <- Einp, Ebs. lia.
          - rewrite sp_minus by lia. lia.
          - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
            rewrite Z.mod_add by lia. exact Hsp.
          - exact Hfc'. }
        intros [] st2 ms2 Hpost2.
        destruct Hpost2 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                            FF2 & fc2 & m2 & Ems & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
        subst ms2. destruct HR2 as [Ea0 Hcp2].
        replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x104)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x104)%Z)) by (apply bv_eq; vm_compute; reflexivity).
        cbv beta.
        (* what memcpy kept: the state block, [in] around the copy, gz_write's frame, the caller's buffer *)
        assert (Hblk2 : agree_on mm1 m2 file GZ_STATE_SIZE).
        { eapply keeps_agree_iv; [exact Hkp2| right; right; left; reflexivity| cbn [fst snd]; rewrite <- Efile1; lia|].
          cbn [fst snd]. rewrite <- Efile1. lia. }
        pose proof (rw_cells_agree usegs mm1 m2 _ _ Hhead1
                      ltac:(intros x Hx; apply Hblk2; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hhead2.
        pose proof (rw_cells_agree usegs mm1 m2 _ _ Hzs1
                      ltac:(intros x Hx; apply Hblk2; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hzs2.
        assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -64)
                        [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (rw_cells_agree usegs mm1 m2 _ _ FR1). intros x Hx. cbn in Hx.
          apply (Labove _ _ _ _ _ _ _ x Hfr2); [rewrite sp_minus by lia; lia| exact I]. }
        assert (Hbf2 : bytes_at usegs m2 Bf (gz_bytes buf)).
        { apply (bytes_at_agree usegs mm1 m2 _ _ Hbf1). intros x Hx.
          apply (Labove _ _ _ _ _ _ _ x Hfr2); [rewrite sp_minus by lia; lia| exact I]. }
        assert (Hin2 : u8arr usegs m2 inp (gz_bytes (lput data have bs))).
        { assert (Elp : lput data have bs
                        = firstn (Z.to_nat have) data ++ bs ++ skipn (Z.to_nat copy) (skipn (Z.to_nat have) data)).
          { unfold lput. f_equal. f_equal. rewrite skipn_skipn. f_equal. unfold zlen in Ebs. lia. }
          rewrite Elp. unfold gz_bytes. rewrite !map_app.
          apply (proj2 (u8arr_app _ _ _ _)). split.
          - apply (u8arr_agree usegs mm1 m2 _ _ HinA).
            eapply keeps_agree_iv; [exact Hkp2| left; reflexivity| rewrite <- Einp; lia|].
            rewrite length_map, length_firstn. unfold zlen in Edata. rewrite <- Einp. lia.
          - rewrite length_map, length_firstn.
            replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat have) (length data))) with (inp + have)
              by (unfold zlen in Edata; lia).
            apply (proj2 (u8arr_app _ _ _ _)). split.
            + rewrite Einp. exact Hcp2.
            + rewrite length_map. change (Z.of_nat (length bs)) with (zlen bs). rewrite Ebs.
              apply (u8arr_agree usegs mm1 m2 _ _ HinC).
              eapply keeps_agree_iv; [exact Hkp2| right; left; reflexivity| rewrite <- Einp, Ebs; lia|].
              rewrite length_map, !length_skipn. unfold zlen in Edata |- *. rewrite <- Einp. lia. }
        clear Hhead1 Hzs1 FR1 Hbf1 HinA HinB HinC Hcp2.
        pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
        pose proof (keep_intro _ Hin2) as KHin2. pose proof (keep_intro _ Hbf2) as KHbf2. clear Hin2 Hbf2.
        pose proof (munch_refl [(file, file + 184)] m2) as MUs. pose proof (wmono_refl usegs m2) as WMs.
        assert (Hxp : - 2 ^ 62 <= x_pos (g_x g1) /\ x_pos (g_x g1) + copy <= 2 ^ 62).
        { rewrite Ep_1. unfold POS_MAX in *. lia. }
        unfold implM. apply impl_from_evt.
        (* MU after memcpy (0x17338): avail_in + copy stored, x.pos + copy checked (signed) and stored, buf + copy in
           s6 checked for wrap and NULL, len - copy left *)
        zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. zstep. zstep. zstep.
        zstep. ubrx1.
        zstep. zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m3 end.
        zstep. ubrx1.
        zstep. zstep. zstep. zstep. ubrx1.
        zstep. zstep.
        try replace (copy + x_pos (g_x g1)) with (x_pos (g_x g1) + copy) in Hhead2 by lia.
        (* the handle is [g2] now: the copy in [in], avail_in and x.pos [copy] further *)
        set (g2 := set_pos (x_pos (g_x g1) + copy) (set_ain (s_ain (g_strm g1) + copy) (set_inb (lput data have bs) g1))).
        unfold keep in KHin2, KHbf2.
        assert (Elen : zlen (lput data have bs) = zlen data) by (apply lput_len; [lia| rewrite Ebs; lia]).
        assert (Hsep_in1 : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
        { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D.
          rewrite (zf_owned_split _ _ g1 pin ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Epin)) in D.
          cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
          rewrite <- Efile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. fold data in D1. rewrite Edata in D1. lia. }
        assert (Hin3 : u8arr usegs m3 inp (gz_bytes (lput data have bs))).
        { eapply u8arr_transport; [exact KHin2| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
          split; [| exact I]. unfold zlen in Elen, Edata. lia. }
        assert (Hbf3 : bytes_at usegs m3 Bf (gz_bytes buf)).
        { eapply bytes_at_transport; [exact KHbf2| exact MUs|]. cbn. split; [| exact I].
          unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
        assert (Hrel3 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 file g2).
        { rewrite Efile1.
          eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                   mm1 m3 g1 g2 nxt1 inp outp1 start1 skip1 ni1 (inp + in_off g1) no1 ti1 to1 how1 eof1 past1 rst1 ao1
                   pad01 pad11 p11 p21 nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
          - rewrite Esz1. exact Hsz.
          - exact Hfields1.
          - exact Hmem1.
          - rewrite <- Efile1. exact Hz1.
          - exact Hdisj1.
          - exact Hrng1.
          - apply (keeps_trans usegs _ mm1 m2 m3).
            + eapply keeps_sub; [exact Hkp2|]. apply not_outside_sub. apply Forall_cons.
              * exists (addr (g_self g1), addr (g_self g1) + GZ_STATE_SIZE). split; [right; right; left; reflexivity|].
                cbn [fst snd]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
              * apply Forall_forall. intros iv Hiv. exists iv. split; [| lia]. right. right. right. exact Hiv.
            + eapply zf_hzin_keeps; [rewrite Esz1; exact Hsz| rewrite Ein1; exact Epin| exact Hdisj1| | exact WMs].
              eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
              rewrite <- Efile1 in Hx. split; [lia| exact I].
          - rewrite <- Efile1. exact Hhead2.
          - rewrite <- Efile1. exact Hzs2.
          - destruct Hfields1 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
            refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj _ (conj (proj1 H8) _)))))))).
            + intros _. change (s_src (g_strm g2)) with (s_src (g_strm g1)). rewrite Esrc1. reflexivity.
            + (* P1: next_in stays at in + offset, the copy after the pending input *)
              intros _. split.
              * intros _. change (s_src (g_strm g2)) with (s_src (g_strm g1)). rewrite Esrc1. left.
                split; [reflexivity|]. change (b_data (g_in g2)) with (lput data have bs). rewrite Elen, Edata.
                unfold have in Hcp. lia.
              * intros Hs0. exfalso. change (g_size g2) with (g_size g1) in Hs0. rewrite Esz1 in Hs0. exact (Hsz Hs0).
          - exact Hin3.
          - intros _. exists (in_off g1). split; [change (s_src (g_strm g2)) with (s_src (g_strm g1)); exact Esrc1|].
            split; [exact Hoff1|]. change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy).
            change (b_data (g_in g2)) with (lput data have bs). rewrite Elen, Edata. unfold have in Hcp. lia.
          - reflexivity.
          - reflexivity.
          - exact Elen.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity. }
        assert (Hin_b : In (file, file + 248)
                          (fp_of addr ([(g_self g1, GZ_STATE_SIZE)] ++ (pin, zlen data) :: zf_rest dblocks iblocks g1)))
          by (left; cbn; rewrite Efile1; reflexivity).
        destruct (Lown c st2 m2 m3 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv2) as [Henv3 Hf3].
        { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
          pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
        { exact WMs. }
        { exact Hmi2. }
        assert (Eown : owned dblocks iblocks (Some g2)
                       = [(g_self g1, GZ_STATE_SIZE)] ++ (pin, zlen data) :: zf_rest dblocks iblocks g1).
        { change (owned dblocks iblocks (Some g2)) with ((g_self g2, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
          rewrite (zf_owned_split _ _ g2 pin ltac:(change (g_size g2) with (g_size g1); rewrite Esz1; exact Hsz)
                     ltac:(change (b_ptr (g_in g2)) with (b_ptr (g_in g1)); rewrite Ein1; exact Epin)).
          replace (zlen (b_data (g_in g2))) with (zlen data) by exact (eq_sym Elen). reflexivity. }
        pose proof Hwk1 as (Edir1 & Ep1 & Eu1 & Hsr1 & Hrr1 & Hfl1 & Hsin1 & Hswt1).
        assert (Hwi3 : WI (d + copy) g2 st2 m3).
        { split.
          { split; [exact Edir1|]. split; [cbn; lia|]. split; [unfold gz_used in Eu1 |- *; cbn; lia|].
            split; [intros _; exists (in_off g1); change (s_src (g_strm g2)) with (s_src (g_strm g1)); exact Esrc1|].
            split.
            { intros _ _. change (in_off g2) with (in_off g1).
              change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy).
              change (g_size g2) with (g_size g1). rewrite Esz1. unfold have in Hcp. lia. }
            (* the copy lands after the pending input, which starts at [in] (or there was none) *)
            split.
            { intros Hfg _. change (in_off g2) with (in_off g1).
              destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [Z0|Z0].
              - unfold g1. rewrite Z0. reflexivity.
              - rewrite <- Ea_1 in Z0. exact (Hfl1 Hfg Z0). }
            split; [intros _; exists (in_off g1); change (s_src (g_strm g2)) with (s_src (g_strm g1)); exact Esrc1|].
            exact Hswt1. }
          split; [rewrite Eown; exact Henv3|].
          split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Ltrans _ _ _ _ _ _ _ _ _
                           (Lmono _ _ _ _ _ _ _ [] [] Hfr2 Hspm (fun x H => H))
                           (Lmono _ _ _ _ _ _ _ [] [] Hf3 Hspm (fun x H => H))))|].
          split; [exact FR2|].
          split; [exact Efile1|]. split; [exact Efd1|]. split; [exact Emode1|].
          split; [exact Hrel3|].
          split; [apply wr_ok_cp; [exact Hok1| exact Elen| lia| rewrite Ep_1; lia]|].
          split; [split; [intros E; exfalso; change (g_size g2) with (g_size g1) in E; rewrite Esz1 in E; exact (Hsz E)
                         | exact (proj2 Hfresh1)]|].
          split; [exact Hmsg1|]. split; [exact Houtk1| exact Hbf3]. }
        destruct (Z.eq_dec (len - d - copy) 0) as [E0|N0].
        + (* all of buf in: len *)
          rewrite E0. first [if_lit | idtac]. ileave.
          change (0 =? 0) with true. cbv iota.
          rewrite gret_mret. apply implM_ret. unfold QW. cbn [fst snd].
          apply (EPI g2 st2 m3 (d + copy) len); [exact (WIE _ _ _ _ Hwi3)| exact Hfc2| lia| lia| intros _; exact Hwi3
                                                | intros E; exfalso; exact (E eq_refl)| reflexivity].
        + (* [in] full: compress it, then the next round *)
          zhide len copy d d. br Kz. unfold zkeep in *.
          zstep. zstep. zstep. ileave.
          rewrite (proj2 (Z.eqb_neq _ _) N0). cbv iota. rewrite gbind_mbind.
          eapply (CALLC g2 st2 m3 (d + copy) (symaddr (Symbols.Ubsan.s_gz_write + 0x154)%Z)); [exact Hwi3| exact Hfc2| | |].
          { change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy). unfold have in Hcp. lia. }
          { change (g_size g2) with (g_size g1). rewrite Esz1. exact Hsz. }
          intros g3 r st3 m4 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
                 Hwe4 Hfc4 Hr4 Esz4 Hok4 Herr4 Hagc4 Esk4.
          replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x154)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x154)%Z)) by (apply bv_eq; vm_compute; reflexivity).
          cbv beta iota.
          destruct Hr4 as [-> | ->].
          { destruct (Hok4 eq_refl) as [Hwi4 Hain4].
            change (0 =? -1) with false. cbv iota.
            unfold implM. apply impl_from_evt.
            zstep. zstep. first [if_lit | idtac]. ileave.
            replace (len - d - copy) with (len - (d + copy)) by lia.
            rewrite skipn_skipn, <- Z2Nat.inj_add by lia. replace (copy + d) with (d + copy) by lia.
            replace (Bf + d + copy) with (Bf + (d + copy)) by lia.
            eapply IH; [exact Hwi4| exact Hfc4| | first [ (zhide len copy d d; lia) | lia ]| | first [exact (eq_trans Esk4 Hsk1)| rewrite Esk4; exact Hsk1]].
            { rewrite Esz4. change (g_size g2) with (g_size g1). rewrite Esz1. exact Hsz. }
            { rewrite Esz4. change (g_size g2) with (g_size g1). rewrite Esz1. exact Hls. } }
          (* the write failed (0x17ae0): the [d + copy] bytes taken if it was a blocked write ([again]), else 0,
             through the epilogue *)
          change (-1 =? -1) with true. cbv iota. rewrite gret_mret. apply implM_ret.
          pose proof Hwe4 as (_ & _ & _ & _ & _ & _ & _ & Hrel4 & Hok4' & _).
          pose proof Hok4' as Hok4''. gz_ok_parts Hok4''.
          destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4
                             & ao4 & pad04 & pad14 & p14 & p24 & Hhead4 & _).
          assert (L4 : (16 <= length pad04)%nat) by (eapply head_cells_pad0_len; exact Hhead4).
          unfold gz_head in Hhead4. rewrite (pad0_14_again g3 pad04 L4) in Hhead4.
          eapply (rw_cb4_c4_at _ _ _ 14 (wz (g_again g3))) in Hhead4; [| reflexivity].
          cbn [firstn skipn app] in Hhead4.
          (* MU at 0x17388: s2 := s6 (buf + d + copy), then the test of gz_comp's -1 *)
          zstep. zstep. first [if_lit | idtac].
          zstep. rewrite sx32_wz by lia.
          zhide sp lo file stack_of. to_epi (symaddr (Symbols.Ubsan.s_gz_write + 0x21c)%Z). unfold zkeep in *.
          unfold QW. cbn [fst snd].
          (* every lia here over a cut context: in the round's full context one takes minutes *)
          eapply (EPI g3 st3 m4 (d + copy)); [exact Hwe4| exact Hfc4| clear - Hd Hcp; lia
                                              | clear - Hd Hcp; destruct (negb (g_again g3 =? 0)); lia
                                              | clear - Hd Hcp N0; destruct (negb (g_again g3 =? 0)); intros E; exfalso; lia
                                              | intros _; split; [exact (Herr4 eq_refl)| split; [| split; [exact (Hagc4 eq_refl)| left; intros _; first [exact (eq_trans Esk4 Hsk1)| rewrite Esk4; exact Hsk1]]]]
                                              | ].
          { destruct (Z.eqb_spec (g_again g3) 0) as [E|E]; cbn [negb];
              [intros C; exfalso; exact (C eq_refl)| intros _; exact E]. }
          (* the result word: (seqz(again) - 1) & (len - left); the hidden walk left len - left unreduced *)
          rewrite land_sel2 by (clear - Hagain0 Hd Hcp Hlen; lia).
          f_equal. destruct (negb (g_again g3 =? 0)); [| reflexivity].
          rewrite (Z.mod_small len) by (clear - Hlen; lia).
          rewrite (Z.mod_small (len - d - copy)) by (clear - Hd Hcp Hlen; lia).
          rewrite Z.mod_small by (clear - Hd Hcp Hlen; lia). reflexivity. }
      zstep. brf Kc.
      - apply JN2. unfold copy. rewrite Z.min_r by lia. reflexivity.
      - zstep. apply JN2. unfold copy. rewrite Z.min_l by lia. reflexivity. }
    brf Ka.
    - (* nothing pending: next_in = in *)
      assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia| lia]).
      assert (Eg1 : g1 = set_src (SrcIn 0) gh) by (unfold g1; rewrite Ha0; reflexivity).
      pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
      pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl usegs mm) as WMs.
      pose proof (keep_intro _ Hbf') as KHbf. clear Hbf'.
      pose proof (Hmem) as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
      pose proof (keep_intro _ Hin) as KHin. clear Hin.
      zstep. zstep. zstep. zstep. ubrx1.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into mm1 end.
      unfold keep in KHbf, KHin.
      assert (Hbf1 : bytes_at usegs mm1 Bf (gz_bytes buf)).
      { eapply bytes_at_transport; [exact KHbf| exact MUs|]. cbn. split; [| exact I].
        unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
      assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
      { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
      assert (Hin1 : u8arr usegs mm1 inp (gz_bytes (b_data (g_in gh)))).
      { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Hdl. lia. }
      assert (Hrel1 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm1 file
                        (set_src (SrcIn 0) gh)).
      { rewrite Efile.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 mm mm1 gh (set_src (SrcIn 0) gh) nxt inp outp start skip ni inp no ti to how eof past rst ao pad0
                 pad1 p1 p2 nxt start skip no how eof past rst ao).
        - exact Hsz.
        - exact Hfields0.
        - exact Hmem.
        - rewrite <- Efile. exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
          eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile in Hx. split; [lia| exact I].
        - rewrite <- Efile. exact Hhead.
        - rewrite <- Efile. exact Hzs.
        - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj (proj1 F8) _)))))))).
          + intros E. exfalso. exact (E Ha0).
          + (* P1: next_in = in, nothing pending *)
            intros _. split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz Hs0)].
        - exact Hin1.
        - intros E. exfalso. exact (E Ha0).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
      destruct (Lown c st mm mm1 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv') as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
      { exact WMs. }
      { exact Hmi. }
      apply (JN mm1 (Z_to_bv 64 (inp + s_ain (g_strm gh))) (Z_to_bv 64 inp)); rewrite Eg1.
      + split.
        { split; [exact Edir|]. split; [exact Ep|]. split; [exact Eu|].
          split; [intros E; exfalso; exact (E Ha0)|].
          split; [intros _ E; exfalso; exact (E Ha0)|]. split; [intros _ E; exfalso; exact (E Ha0)|].
          split; [intros _; exists 0; reflexivity| exact Hswt]. }
        split; [exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H)))|].
        split; [exact FR'|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel1|]. split; [exact (wr_ok_src gh _ Hok')|].
        split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'| exact Hbf1].
      + reflexivity.
      + cbn. lia.
      + cbn. lia.
      + replace (inp + in_off (set_src (SrcIn 0) gh)) with inp by (cbn; lia).
        pose proof (rw_cells_bytes_at usegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb).
      + f_equal. cbn. lia.
      + f_equal. cbn. lia.
    - (* pending input, at in + its offset *)
      assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity| lia]).
      assert (Eg1 : g1 = gh) by (unfold g1; rewrite (proj2 (Z.eqb_neq _ _) Ha); reflexivity).
      destruct (Hsr Ha) as [off Eoff].
      pose proof Hmem as (_ & _ & Hus & _). specialize (Hus Ha). rewrite Eoff in Hus.
      specialize (F7 Ha). rewrite Eoff in F7.
      zstep. zstep. zstep. ubrx2.
      apply (JN mm (Z_to_bv 64 (ni + s_ain (g_strm gh))) (Z_to_bv 64 ni)); rewrite Eg1.
      + exact Hwi.
      + unfold in_off. rewrite Eoff. reflexivity.
      + unfold in_off. rewrite Eoff. lia.
      + exact (Hrr Hsz Ha).
      + unfold in_off. rewrite Eoff, <- F7.
        pose proof (rw_cells_bytes_at usegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb).
      + unfold in_off. rewrite Eoff, F7. reflexivity.
      + unfold in_off. rewrite Eoff, F7. reflexivity. }
  (* the direct round at 0x17b0c (nothing pending): next_in = buf, avail_in = len (below UINT_MAX: one round);
     after gz_comp x.pos moves by what it consumed (all of it), and next_in goes back to in *)
  assert (DL : forall n gx st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' : word)
                      (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 gx st mm -> frm0 fc' -> g_size gx <> 0 -> s_ain (g_strm gx) = 0 -> g_seek gx = 0 ->
     implM usegs (gbind gops (gz_wdir_loop gops gfuel n (set_src (SrcUser buf 0) gx) len)
                    (fun y => match y with
                              | (g3, fl) => match fl with
                                            | None => gret gops (set_src (SrcIn 0) g3, len)
                                            | Some lft => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0)
                                            end
                              end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x188)%Z)) fc' None mm (seg_rom usegs))).
  { intros n gx st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' F' fc'
           Hwi Hfc' Hsz Ha0 Hskx.
    destruct n as [|n].
    { cbn [gz_wdir_loop]. rewrite gunr_munr, gbind_mbind.
      apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros ? ? ? []]. }
    pose proof Hwi as (Hwk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    assert (Hxu : x_pos (g_x gx) <= gz_used g + 0).
    { pose proof Eu as E. unfold gz_used in E at 1. destruct (g_seek gx =? 0); lia. }
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    pose proof Hfields as Hfields0.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (F1 Hsz) as (pin & Epin & Einp).
    assert (Hdl : zlen (b_data (g_in gx)) = 2 * g_size gx) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
    cbn [gz_wdir_loop]. replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
    pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
    pose proof (Hheap _ _ _ _ _ _ _ Henv') as Hhbx.
    pose proof Hmem as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
    pose proof (keep_intro _ Hin) as KHin. pose proof (keep_intro _ Hbf') as KHbf. clear Hin Hbf'.
    pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl usegs mm) as WMs.
    unfold implM. apply impl_from_evt.
    zstep. zstep. zstep. zstep. zstep. zstep.
    br Kb.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m1 end.
    (* the handle is [g2] now: the caller's buffer pending, len of it *)
    set (gs := set_src (SrcUser buf 0) gx).
    set (g2 := set_ain len gs).
    unfold keep in KHin, KHbf.
    assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gx <= file).
    { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gx pin Hsz Epin) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
    assert (Hin1 : u8arr usegs m1 inp (gz_bytes (b_data (g_in gx)))).
    { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl. lia. }
    assert (Hbf1 : bytes_at usegs m1 Bf (gz_bytes buf)).
    { eapply bytes_at_transport; [exact KHbf| exact MUs|]. cbn. split; [| exact I].
      unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
    assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m1 file g2).
    { rewrite Efile.
      eapply (gz_rel_zin2 usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
               mm m1 gx g2 nxt inp outp start skip ni Bf no ti to how eof past rst ao pad0 pad1 p1 p2
               nxt start skip no how eof past rst ao).
      - exact Hsz.
      - exact Hfields0.
      - exact Hmem.
      - rewrite <- Efile. exact Hz.
      - exact Hdisj.
      - exact Hrng.
      - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
        eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        rewrite <- Efile in Hx. split; [lia| exact I].
      - rewrite <- Efile. exact Hhead.
      - rewrite <- Efile. exact Hzs.
      - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj (proj1 F8) _)))))))).
        + intros _. exact I.
        + (* P1: the caller's buffer pending (SrcUser): no pin *)
          intros _. split; [intros _; cbn; exact I| intros Hs0; exfalso; exact (Hsz Hs0)].
      - exact Hin1.
      - intros _. exists Bf. split; [lia|]. split; [exact Hbf1|].
        split.
        { change (gz_fp addr dblocks iblocks g2) with (fp_of addr (owned dblocks iblocks (Some gx))).
          refine (Forall_impl _ _ Hhbx). intros [a b] Hab. cbn [fst snd] in Hab |- *. right. lia. }
        split; [lia|]. split; [rewrite Ebl; lia|]. split; [lia|]. change (s_ain (g_strm g2)) with len. lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gx))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    destruct (Lown c st mm m1 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv') as [Henv2 Hf2].
    { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WMs. }
    { exact Hmi. }
    zstep. zstep. zstep. ileave.
    rewrite !gbind_mbind.
    match goal with |- implM _ (mbind _ ?k) _ _ _ =>
      apply implM_bind with (Q1 := fun y s' ms' => implM usegs (k y) s' Q ms'); [| intros y s' ms' Hy; exact Hy] end.
    eapply implM_bind.
    { pose proof (Hcomp g2 file 0) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
      eapply HC.
      - unfold Z_BLOCK. lia.
      - exact Emode'.
      - split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')].
      - exact Hmsg'.
      - exact Houtk'.
      - change (s_ain (g_strm g2)) with len. lia.
      - exact Henv2.
      - split.
        { split; [split; [split; [exact Efile| exact Hrel2]|]| reflexivity].
          intros g0 Eg0. inversion Eg0; subst g0. split; [| split; [lia| unfold GZ_STATE_SIZE; lia]].
          apply wr_ok_ain; [apply wr_ok_src; exact Hok'| lia]. }
        split; [rewrite gzw_wz; reflexivity|].
        split; [change (g_fd g2) with (g_fd gx); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr'
                   (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))) Hwr)|].
        intros bs off ua Esrc Ha Hua Hub Hb.
        change (s_src (g_strm g2)) with (SrcUser buf 0) in Esrc. inversion Esrc; subst bs off.
        assert (Eua : Z_to_bv 64 (ua + 0) = Z_to_bv 64 Bf).
        { apply (le8_bytes_unique m1 (file + 136)); [exact Hb|].
          pose proof (rw_cells_bytes_at usegs _ _ _ Hzs) as Hb2. cbn [cells_bytes cbytes] in Hb2.
          apply bytes_at_app in Hb2. exact (proj1 Hb2). }
        apply (f_equal bv_unsigned) in Eua. rewrite !unsigned_lit in Eua by lia.
        rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc'. }
    intros [g4 r] st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        FF1 & fc1 & m2 & Ems & Hfc1 & Henv3 & Hfr3 & Hkp3 & HR1).
    subst ms1. cbn [fst snd] in Henv3, HR1.
    destruct HR1 as (Hok0 & Hokm & Eseek4 & Hwb4 & Eu4 & Hr4 & Esz4 & Ep4 & Hain4 & Edir4 & _ & _ & Hle4 & Hag4).
    (* the handle at the full relation either way: res_w at 0; at -1 comp_fin's left side (Z_NO_FLUSH) *)
    assert (HX : e0 = gzw r /\ file = addr (g_self g4)
                 /\ gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g4
                 /\ gz_ok g4 /\ fresh_ok g4 /\ msg_ok g4 /\ out_ok g4).
    { destruct Hr4 as [Er|Er].
      - destruct (Hok0 Er) as ([Eax Hgzfx] & Hfreshx & Hmsgx & Houtkx).
        pose proof Hgzfx as [[Hfilex Hrelx] Hokx]. destruct (Hokx g4 eq_refl) as [Hgokx _].
        split; [exact Eax|]. split; [exact Hfilex|]. split; [exact Hrelx|].
        split; [exact Hgokx|]. split; [exact Hfreshx|]. split; [exact Hmsgx| exact Houtkx].
      - destruct (Hokm Er) as (([Eax Hgzfx] & Hfreshx & Hmsgx & Houtkx) & _ & Hfinx).
        pose proof Hgzfx as [[Hfilex _] Hokx]. destruct (Hokx g4 eq_refl) as [Hgokx _].
        assert (Hrelx : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g4).
        { unfold comp_fin in Hfinx. cbn [fst] in Hfinx.
          destruct Hfinx as [[[_ Hrz] _]| [Ef _]]; [exact Hrz| unfold Z_FINISH in Ef; discriminate Ef]. }
        split; [exact Eax|]. split; [exact Hfilex|]. split; [exact Hrelx|].
        split; [exact Hgokx|]. split; [exact Hfreshx|]. split; [exact Hmsgx| exact Houtkx]. }
    destruct HX as (Ea0 & Hfile4 & Hrel4 & Hgok4 & Hfresh4 & Hmsg4 & Houtk4).
    subst e0.
    destruct Hwb4 as (Emd4 & Efd4 & _ & _ & Hsw4).
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x1b4)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x1b4)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    cbv beta iota zeta.
    destruct Hr4 as [-> | ->].
    2: {
    (* -1, a failed gz_comp (0x17b38): the bytes it consumed counted, then 0x17b74: next_in = in, nothing pending,
       and the bytes taken if it was a blocked write ([again]), else 0, through the epilogue *)
    change (-1 =? -1) with true. cbv iota.
    rewrite gret_mret. apply implM_ret. cbv beta.
    assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs m1 m2 _ _ FR'). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hbf2 : bytes_at usegs m2 Bf (gz_bytes buf)).
    { apply (bytes_at_agree usegs m1 m2 _ _ Hbf1). intros x Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
    clear Hhead Hzs Hfields0 F1 F2 F3 F4 F5 F6 F7 F8 Hmem Hz Hdisj Hrng KHin KHbf MUs WMs Hin1 Hbf1 Hrel2 FR'.
    pose proof Hgok4 as Hgok4'. gz_ok_parts Hgok4'.
    assert (Hsz4 : g_size g4 <> 0) by (rewrite (Esz4 Hsz); exact Hsz).
    assert (Hai4 : 0 <= s_ain (g_strm g4) <= len) by (cbn in Hle4; lia).
    destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4
                       & ao4 & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
    assert (L4 : (16 <= length pad04)%nat) by (eapply head_cells_pad0_len; exact Hhead4).
    unfold gz_head in Hhead4. unfold GZ_OFF_STRM, zs_head in Hzs4.
    cbn [fst snd] in Hhead4, Hzs4, Hfields4, Hmem4, Hz4, Hdisj4, Hrng4, Hfile4, Hgok4.
    pose proof Hfields4 as Hfields40. destruct Hfields4 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
    destruct (G1 Hsz4) as (pin4 & Epin4 & Einp4).
    assert (Hdl4 : zlen (b_data (g_in g4)) = 2 * g_size g4)
      by (rewrite (Hinlen0 Hsz4), Emd4; change (g_mode g2) with (g_mode gx); rewrite Emode'; reflexivity).
    assert (Hsep_in4 : file + 248 <= inp4 \/ inp4 + 2 * g_size g4 <= file).
    { pose proof Hdisj4 as D. unfold gz_fp, gz_allocs, fp_of in D.
      rewrite (zf_owned_split _ _ g4 pin4 Hsz4 Epin4) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite <- Hfile4, <- Einp4 in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl4 in D1. lia. }
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi4.
    pose proof Hmem4 as Hm4. destruct Hm4 as (Hin4 & _). specialize (Hin4 Hsz4).
    pose proof (keep_intro _ Hin4) as KHin4. pose proof (keep_intro _ Hbf2) as KHbf2. clear Hin4 Hbf2.
    pose proof (munch_refl [(file, file + 184)] m2) as MUs4. pose proof (wmono_refl usegs m2) as WMs4.
    zhide sp lo file stack_of. unfold zkeep in Hai4, Hlen.
    zstep. rewrite sx32_wz by lia.
    (* MU (0x173ec ..): x.pos and the zext of n - avail_in, then x.pos + (n - avail_in) checked for signed overflow
       before its store (the plain text's do 7 zstep, with the check) *)
    do 4 zstep. unfold zkeep in *.
    try lazymatch goal with
    | |- context [bv_swrap 32 (len - ?u)] =>
        first [ replace u with (s_ain (g_strm g4)) in * by (first [reflexivity
                                                                  | rewrite unsigned_lit by lia; reflexivity
                                                                  | symmetry; apply unsigned_lit; lia]) ]
    end.
    assert (Ek : bv_swrap 32 (len - s_ain (g_strm g4)) mod 18446744073709551616 mod 4294967296
                 = len - s_ain (g_strm g4))
      by (clear - Hai4 Hlen; rewrite SysStep.swrap32_small by lia; rewrite !Z.mod_small by lia; reflexivity).
    rewrite Ek.
    assert (Hxp4 : - 2 ^ 62 <= x_pos (g_x g4) /\ x_pos (g_x g4) + len <= 2 ^ 62)
      by (clear - Ep4 Hxu HroomG Hpos; change (x_pos (g_x g2)) with (x_pos (g_x gx)) in Ep4; unfold POS_MAX in *;
          lia).
    zhide sp lo file stack_of. unfold zkeep in Hxp4, Hai4, Hlen.
    do 3 zstep. zstep. ubrx1.
    zstep. zstep. unfold zkeep in *.
    try rewrite Ek in Hhead4.
    zstep. first [if_lit | idtac].
    zstep.
    (* the again word, read as a word cell and laid back *)
    rewrite (pad0_14_again g4 pad04 L4) in Hhead4.
    eapply (rw_cb4_c4_at _ _ _ 14 (wz (g_again g4))) in Hhead4; [| reflexivity].
    cbn [firstn skipn app] in Hhead4.
    zstep. rewrite sx32_wz by lia.
    eapply (rw_c4_cb4_at _ _ _ 14 (wz (g_again g4))) in Hhead4; [| reflexivity].
    cbn [firstn skipn app] in Hhead4.
    rewrite <- (pad0_14_again g4 pad04 L4) in Hhead4.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m3 end.
    zhide sp lo file stack_of. to_epi (symaddr (Symbols.Ubsan.s_gz_write + 0x21c)%Z). unfold zkeep in *.
    set (g5 := set_src (SrcIn 0) (set_ain 0 (set_pos (x_pos (g_x g4) + (len - s_ain (g_strm g4))) g4))).
    unfold keep in KHin4, KHbf2.
    assert (Hin5 : u8arr usegs m3 inp4 (gz_bytes (b_data (g_in g4)))).
    { eapply u8arr_transport; [exact KHin4| exact MUs4| exact WMs4|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl4. first [ clear - Hdl4 Hsep_in4; lia | lia ]. }
    assert (Hbf5 : bytes_at usegs m3 Bf (gz_bytes buf)).
    { eapply bytes_at_transport; [exact KHbf2| exact MUs4|]. cbn. split; [| exact I].
      unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
    assert (Hrel5 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 file g5).
    { rewrite Hfile4.
      eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
               m2 m3 g4 g5 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4
               pad04 pad14 p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4).
      - exact Hsz4.
      - exact Hfields40.
      - exact Hmem4.
      - rewrite <- Hfile4. exact Hz4.
      - exact Hdisj4.
      - exact Hrng4.
      - eapply zf_hzin_keeps; [exact Hsz4| exact Epin4| exact Hdisj4| | exact WMs4].
        eapply munch_weaken; [| exact MUs4]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        rewrite <- Hfile4 in Hx. split; [lia| exact I].
      - rewrite <- Hfile4. exact Hhead4.
      - rewrite <- Hfile4. exact Hzs4.
      - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj _ (conj (proj1 G8) _)))))))); [| intros _; split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz4 Hs0)]].
        intros Ha. exfalso. cbn in Ha. lia.
      - exact Hin5.
      - intros Ha. exfalso. cbn in Ha. lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    assert (Hin_b4 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g4))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Hfile4; reflexivity).
    destruct (Lown c st1 m2 m3 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv3) as [Henv5 Hf5].
    { eapply munch_weaken; [| exact MUs4]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b4 Hx). lia. }
    { exact WMs4. }
    { exact Hmi4. }
    assert (Hwi5 : WI len g5 st1 m3).
    { split.
      { split; [change (g_direct g5) with (g_direct g4); rewrite Edir4; exact Edir|].
        split; [cbn; rewrite Ep4; cbn; lia|].
        split; [unfold gz_used in Eu4, Eu |- *; cbn in Eu4 |- *; lia|].
        split; [intros Ha; exfalso; cbn in Ha; lia|].
        split; [intros _ Ha; exfalso; cbn in Ha; lia|]. split; [intros _ Ha; exfalso; cbn in Ha; lia|].
        split; [intros _; exists 0; reflexivity| intros Hw; exact (Hsw4 (Hswt Hw))]. }
      split; [exact Henv5|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
                       (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))
                       (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ _ _ [] [] Hfr3 Hspm (fun x H => H))
                          (Lmono _ _ _ _ _ _ _ [] [] Hf5 Hspm (fun x H => H)))))|].
      split; [exact FR2|].
      split; [exact Hfile4|]. split; [change (g_fd g5) with (g_fd g4); rewrite Efd4; exact Efd|].
      split; [change (g_mode g5) with (g_mode g4); rewrite Emd4; exact Emode'|].
      split; [exact Hrel5|].
      split; [apply wr_ok_src; apply wr_ok_ain; [apply wr_ok_pos; [exact Hgok4| rewrite Ep4; cbn; lia]| lia]|].
      split; [split; [intros E; exfalso; exact (Hsz4 E)| exact (proj2 Hfresh4)]|].
      split; [exact Hmsg4|]. split; [exact Houtk4| exact Hbf5]. }
    apply evt_done. cbv beta iota. rewrite gret_mret. apply implM_ret.
    eapply (EPI g5 st1 m3 len); [exact (WIE _ _ _ _ Hwi5)| exact Hfc1| lia
                                | destruct (negb (g_again g5 =? 0)); lia
                                | intros _; exact Hwi5
                                | intros _; split; [exact (proj1 (proj2 (Hokm eq_refl)))| split; [| split; [exact (Hag4 eq_refl)| left; intros _; first [exact (eq_trans Eseek4 Hskx)| (change (g_seek g5) with (g_seek g4); rewrite Eseek4; exact Hskx)]]]]
                                | ].
    { destruct (Z.eqb_spec (g_again g5) 0) as [E|E]; cbn [negb];
        [intros C; exfalso; exact (C eq_refl)| intros _; exact E]. }
    (* the result word: (seqz(again) - 1) & (len - left); 1.4 (A): again is 0 here (gz_comp's line, size not 0),
       so it is 0 *)
    assert (Hag0 : g_again g4 = 0) by (destruct (Hag4 eq_refl) as [E|E]; [exact E| exfalso; exact (Hsz4 E)]).
    try change (g_again g5) with (g_again g4). rewrite Hag0. cbn [negb Z.eqb].
    first [ rewrite land_sel2 by lia; reflexivity
          | replace ((Z.b2z (0 <? 1) + -1) mod 18446744073709551616) with 0 by reflexivity;
            rewrite Z.land_0_l; reflexivity
          | rewrite Z.mod_0_l by lia;
            replace ((Z.b2z (0 <? 1) + -1) mod 18446744073709551616) with 0 by reflexivity;
            rewrite Z.land_0_l; reflexivity ]. }
    pose proof (Hain4 eq_refl) as Hain4'.
    change (0 =? -1) with false. cbv iota.
    rewrite Hain4', Z.sub_0_r, Z.sub_diag. change (0 =? 0) with true. cbv iota.
    rewrite gret_mret. apply implM_ret. cbv beta.
    (* what gz_comp kept: gz_write's frame and the caller's buffer *)
    assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs m1 m2 _ _ FR'). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hbf2 : bytes_at usegs m2 Bf (gz_bytes buf)).
    { apply (bytes_at_agree usegs m1 m2 _ _ Hbf1). intros x Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
    clear Hhead Hzs Hfields0 F1 F2 F3 F4 F5 F6 F7 F8 Hmem Hz Hdisj Hrng KHin KHbf MUs WMs Hin1 Hbf1 Hrel2 FR'.
    (* the round's bytes counted at 0x17b38: x.pos + len, then next_in back at in *)
    pose proof Hgok4 as Hgok4'. gz_ok_parts Hgok4'.
    assert (Hsz4 : g_size g4 <> 0) by (rewrite (Esz4 Hsz); exact Hsz).
    destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4
                       & ao4 & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
    unfold gz_head in Hhead4. unfold GZ_OFF_STRM, zs_head in Hzs4.
    cbn [fst snd] in Hhead4, Hzs4, Hfields4, Hmem4, Hz4, Hdisj4, Hrng4, Hfile4, Hgok4.
    rewrite Hain4' in Hzs4.
    pose proof Hfields4 as Hfields40. destruct Hfields4 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
    destruct (G1 Hsz4) as (pin4 & Epin4 & Einp4).
    assert (Hdl4 : zlen (b_data (g_in g4)) = 2 * g_size g4)
      by (rewrite (Hinlen0 Hsz4), Emd4; change (g_mode g2) with (g_mode gx); rewrite Emode'; reflexivity).
    assert (Hsep_in4 : file + 248 <= inp4 \/ inp4 + 2 * g_size g4 <= file).
    { pose proof Hdisj4 as D. unfold gz_fp, gz_allocs, fp_of in D.
      rewrite (zf_owned_split _ _ g4 pin4 Hsz4 Epin4) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite <- Hfile4, <- Einp4 in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl4 in D1. lia. }
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi4.
    pose proof Hmem4 as Hm4. destruct Hm4 as (Hin4 & _). specialize (Hin4 Hsz4).
    pose proof (keep_intro _ Hin4) as KHin4. pose proof (keep_intro _ Hbf2) as KHbf2. clear Hin4 Hbf2.
    pose proof (munch_refl [(file, file + 184)] m2) as MUs4. pose proof (wmono_refl usegs m2) as WMs4.
    (* MU (0x173e8 ..): avail_in (0), x.pos, the zext of n - 0, then x.pos + n checked for signed overflow before
       its store (the plain text's eight steps, with the check) *)
    zhide sp lo file stack_of. unfold zkeep in Hlen.
    zstep. do 4 zstep. unfold zkeep in *.
    try match goal with |- context [bv_swrap 32 (len - ?u)] =>
      replace u with 0 in * by (vm_compute; reflexivity) end.
    assert (Ek : bv_swrap 32 (len - 0) mod 18446744073709551616 mod 4294967296 = len)
      by (clear - Hlen; rewrite Z.sub_0_r, SysStep.swrap32_small by lia; rewrite !Z.mod_small by lia; reflexivity).
    try rewrite Ek.
    assert (Hxp4 : - 2 ^ 62 <= x_pos (g_x g4) /\ x_pos (g_x g4) + len <= 2 ^ 62)
      by (clear - Ep4 Hxu HroomG Hpos; change (x_pos (g_x g2)) with (x_pos (g_x gx)) in Ep4; unfold POS_MAX in *;
          lia).
    zhide sp lo file stack_of. unfold zkeep in Hxp4, Hlen.
    do 3 zstep. zstep. ubrx1.
    zstep. zstep. unfold zkeep in *.
    try rewrite Ek in Hhead4. try rewrite Z.sub_diag.
    zstep. first [if_lit | idtac].
    zstep. first [if_lit | idtac].
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m3 end.
    zstep.
    set (g5 := set_src (SrcIn 0) (set_pos (x_pos (g_x g4) + len) g4)).
    unfold keep in KHin4, KHbf2.
    assert (Hin5 : u8arr usegs m3 inp4 (gz_bytes (b_data (g_in g4)))).
    { eapply u8arr_transport; [exact KHin4| exact MUs4| exact WMs4|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl4. first [ clear - Hdl4 Hsep_in4; lia | lia ]. }
    assert (Hbf5 : bytes_at usegs m3 Bf (gz_bytes buf)).
    { eapply bytes_at_transport; [exact KHbf2| exact MUs4|]. cbn. split; [| exact I].
      unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
    assert (Hrel5 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 file g5).
    { rewrite Hfile4.
      eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
               m2 m3 g4 g5 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4
               pad04 pad14 p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4).
      - exact Hsz4.
      - exact Hfields40.
      - exact Hmem4.
      - rewrite <- Hfile4. exact Hz4.
      - exact Hdisj4.
      - exact Hrng4.
      - eapply zf_hzin_keeps; [exact Hsz4| exact Epin4| exact Hdisj4| | exact WMs4].
        eapply munch_weaken; [| exact MUs4]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        rewrite <- Hfile4 in Hx. split; [lia| exact I].
      - rewrite <- Hfile4. exact Hhead4.
      - rewrite <- Hfile4. replace (s_ain (g_strm g5)) with 0 by (cbn; first [exact Hain4'| symmetry; exact Hain4']).
        exact Hzs4.
      - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj _ (conj (proj1 G8) _)))))))); [| intros _; split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz4 Hs0)]].
        intros Ha. exfalso. cbn in Ha. lia.
      - exact Hin5.
      - intros Ha. exfalso. cbn in Ha. lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    assert (Hin_b4 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g4))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Hfile4; reflexivity).
    destruct (Lown c st1 m2 m3 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv3) as [Henv5 Hf5].
    { eapply munch_weaken; [| exact MUs4]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b4 Hx). lia. }
    { exact WMs4. }
    { exact Hmi4. }
    apply evt_done. cbv beta iota. rewrite gret_mret. apply implM_ret.
    assert (Hwi5 : WI len g5 st1 m3).
    { split.
      { split; [change (g_direct g5) with (g_direct g4); rewrite Edir4; exact Edir|]. split; [cbn; rewrite Ep4; cbn; lia|].
        split; [unfold gz_used in Eu4, Eu |- *; cbn in Eu4 |- *; lia|].
        split; [intros Ha; exfalso; cbn in Ha; lia|].
        split; [intros _ Ha; exfalso; cbn in Ha; lia|]. split; [intros _ Ha; exfalso; cbn in Ha; lia|]. split; [intros _; exists 0; reflexivity| intros Hw; exact (Hsw4 (Hswt Hw))]. }
      split; [exact Henv5|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
                       (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))
                       (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ _ _ [] [] Hfr3 Hspm (fun x H => H))
                          (Lmono _ _ _ _ _ _ _ [] [] Hf5 Hspm (fun x H => H)))))|].
      split; [exact FR2|].
      split; [exact Hfile4|]. split; [change (g_fd g5) with (g_fd g4); rewrite Efd4; exact Efd|]. split; [change (g_mode g5) with (g_mode g4); rewrite Emd4; exact Emode'|].
      split; [exact Hrel5|]. split; [apply wr_ok_src; apply wr_ok_pos; [exact Hgok4| rewrite Ep4; cbn; lia]|].
      split; [split; [intros E; exfalso; exact (Hsz4 E)| exact (proj2 Hfresh4)]|].
      split; [exact Hmsg4|]. split; [exact Houtk4| exact Hbf5]. }
    apply (EPI g5 st1 m3 len len); [exact (WIE _ _ _ _ Hwi5)| exact Hfc1| lia| lia| intros _; exact Hwi5
                                   | intros E; exfalso; exact (E eq_refl)| reflexivity]. }

  (* the direct branch at 0x16f38 ([len] >= [size]): the pending input compressed first, then the round *)
  assert (DIRECT : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' : word)
                          (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < len -> g_seek gh = 0 ->
     implM usegs (gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH
                              else gret gops (gh, 0))
                    (fun x => match x with
                              | (g2, r2) =>
                                  if r2 =? -1 then gret gops (g2, 0)
                                  else gbind gops (gz_wdir_loop gops gfuel gfuel (set_src (SrcUser buf 0) g2) len)
                                         (fun y => match y with (g3, fl) => match fl with None => gret gops (set_src (SrcIn 0) g3, len) | Some lft => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0) end end)
                              end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x16c)%Z)) fc' None mm (seg_rom usegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' F' fc' Hwi Hfc' Hsz
           Hlen0 Hsk.
    pose proof Hwi as (Hwk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Hain31 : s_ain (g_strm gh) < 2 ^ 31).
    { destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E|Ha]; [lia|].
      destruct (Hsr Ha) as [off Eoff]. pose proof Hmem as (_ & _ & Hus & _). specialize (Hus Ha). rewrite Eoff in Hus.
      specialize (Hrr Hsz Ha). unfold in_off in Hrr. rewrite Eoff in Hrr. lia. }
    unfold implM. apply impl_from_evt.
    zstep. rewrite sx32_wz by lia. zstep. brf Ka.
    - (* nothing pending *)
      assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia| lia]).
      ileave. rewrite Ha0. change (negb (0 =? 0)) with false. cbv iota.
      rewrite gbind_mbind, gret_mret. apply implM_ret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply DL; [exact Hwi| exact Hfc'| exact Hsz| exact Ha0| exact Hsk].
    - assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity| lia]).
      zstep. zstep. zstep. ileave.
      rewrite (proj2 (Z.eqb_neq _ _) Ha). change (negb false) with true. cbv iota. rewrite gbind_mbind.
      eapply (CALLC gh st mm 0 (symaddr (Symbols.Ubsan.s_gz_write + 0x180)%Z)); [exact Hwi| exact Hfc'| exact Hain31| exact Hsz|].
      intros g3 r st1 m1 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
             Hwe1 Hfc1 Hr1 Esz1 Hok1 Herr1 Hagc1 Esk1.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x180)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x180)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota.
      destruct Hr1 as [-> | ->].
      + destruct (Hok1 eq_refl) as [Hwi1 Hain1].
        change (0 =? -1) with false. cbv iota.
        unfold implM. apply impl_from_evt.
        zstep. zstep. first [if_lit | idtac]. ileave.
        eapply DL; [exact Hwi1| exact Hfc1| rewrite Esz1; exact Hsz| exact Hain1| first [exact (eq_trans Esk1 Hsk)| rewrite Esk1; exact Hsk]].
      + (* the pending input's gz_comp failed (0x17b6c): 0 *)
        change (-1 =? -1) with true. cbv iota. rewrite gret_mret. apply implM_ret.
        zhide sp lo file stack_of. to_epi (symaddr (Symbols.Ubsan.s_gz_write + 0x21c)%Z). unfold zkeep in *.
        apply (EPI g3 st1 m1 0 0); [exact Hwe1| exact Hfc1| lia| lia| intros E; exfalso; lia
                                  | intros _; split; [exact (Herr1 eq_refl)| split; [intros C; exfalso; exact (C eq_refl)| split; [exact (Hagc1 eq_refl)| left; intros _; first [exact (eq_trans Esk1 Hsk)| rewrite Esk1; exact Hsk]]]]
                                  | reflexivity]. }
  (* the copy loop from its start *)
  assert (COPY0 : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < len -> len < g_size gh -> g_seek gh = 0 ->
     implM usegs (gz_wbuf_loop gops gfuel gfuel gh buf len) st QW
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' (Z_to_bv 64 len) (Z_to_bv 64 (-1))
                s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x7c)%Z)) fc' None mm (seg_rom usegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' t3' t4' t5' t6' F' fc' H1 H2 H3 H4 H5 H6.
    pose proof (COPY gfuel gh st mm 0 ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s6 t3' t4' t5' t6' F' fc'
                  H1 H2 H3 ltac:(clear - H4; lia) H5 H6) as HC0.
    rewrite Z.sub_0_r, Z.add_0_r in HC0. change (skipn (Z.to_nat 0) buf) with buf in HC0. exact HC0. }
  (* at 0x17a40, the skip done: a small write copied, a large one direct *)
  assert (ENTRY : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < len -> g_seek gh = 0 ->
     implM usegs (if len <? g_size gh then
                    gbind gops (gz_wbuf_loop gops gfuel gfuel gh buf len)
                      (fun x => match x with (g2, fl) => gret gops (g2, match fl with None => len | Some lft => if negb (g_again g2 =? 0) then len - lft else 0 end) end)
                  else
                    gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH
                                else gret gops (gh, 0))
                      (fun x => match x with
                                | (g2, r2) =>
                                    if r2 =? -1 then gret gops (g2, 0)
                                    else gbind gops (gz_wdir_loop gops gfuel gfuel (set_src (SrcUser buf 0) g2) len)
                                           (fun y => match y with (g3, fl) => match fl with None => gret gops (set_src (SrcIn 0) g3, len) | Some lft => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0) end end)
                                end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x6c)%Z)) fc' None mm (seg_rom usegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' F' fc'
           Hwi Hfc' Hsz Hlen0 Hsk.
    pose proof Hwi as (Hwk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    unfold implM. apply impl_from_evt.
    zstep. rewrite zx32_wz by lia. zstep. brf Kd.
    - (* len >= size: direct *)
      ileave. replace (len <? g_size gh) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      eapply DIRECT; [exact Hwi| exact Hfc'| exact Hsz| exact Hlen0| exact Hsk].
    - (* len < size: copied *)
      zstep. zstep. ileave. replace (len <? g_size gh) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      rewrite gbind_mbind.
      apply implM_bind with (Q1 := QW).
      + eapply COPY0; [exact Hwi| exact Hfc'| exact Hsz| exact Hlen0| lia| exact Hsk].
      + intros [g2 fl] s' ms' HQ. cbv beta iota. rewrite gret_mret. apply implM_ret. apply evt_done. exact HQ. }
  (* gz_write's body after the seek (ENTRY's model) *)
  pose (MR := fun gh : G =>
    if len <? g_size gh then
      gbind gops (gz_wbuf_loop gops gfuel gfuel gh buf len)
        (fun x => match x with (g2, fl) => gret gops (g2, match fl with None => len | Some lft => if negb (g_again g2 =? 0) then len - lft else 0 end) end)
    else
      gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH else gret gops (gh, 0))
        (fun x => match x with
                  | (g2, r2) =>
                      if r2 =? -1 then gret gops (g2, 0)
                      else gbind gops (gz_wdir_loop gops gfuel gfuel (set_src (SrcUser buf 0) g2) len)
                             (fun y => match y with (g3, fl) => match fl with None => gret gops (set_src (SrcIn 0) g3, len) | Some lft => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0) end end)
                  end)).
  (* at 0x17a28, the buffers allocated: a pending skip's zeros first (1.4: skip <> 0, gz_zero(state)) *)
  assert (SEEK : forall g0 st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 g0 st mm -> frm0 fc' -> g_size g0 <> 0 -> 0 < len -> g_seek g0 = g_seek g ->
     implM usegs (gbind gops (gz_seek_pending gops gfuel g0)
                    (fun x => match x with (g1, r1) => if r1 =? -1 then gret gops (g1, 0) else MR g1 end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x54)%Z)) fc' None mm (seg_rom usegs))).
  { intros g0 st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' F' fc'
           Hwi Hfc' Hsz Hlen0 Hsk0g.
    pose proof Hwi as (Hwk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    pose proof Hfields as Hfields0.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    rewrite F6 in Hhead.
    pose proof (wr_used_ok g0 Hok') as Eu0.
    unfold implM. apply impl_from_evt.
    zstep. zstep. brf Ks.
    - (* no skip pending *)
      assert (Es0 : g_skip g0 = 0) by (first [exact Ks| apply (mod64_int_eq_l _ 0 Ks); lia| lia]).
      ileave. unfold gz_seek_pending. rewrite Es0. change (negb (0 =? 0)) with false. cbv iota.
      rewrite gbind_mbind, gret_mret. apply implM_ret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply ENTRY; [exact Hwi| exact Hfc'| exact Hsz| exact Hlen0| rewrite (gz_ok_seek g0 Hok'), Es0; reflexivity].
    - assert (Es : g_skip g0 <> 0) by (first [exact Ks| intro E; apply Ks; rewrite E; reflexivity| lia]).
      zstep. zstep. ileave.
      unfold gz_seek_pending. rewrite (proj2 (Z.eqb_neq _ _) Es). change (negb false) with true. cbv iota.
      rewrite gbind_mbind.
      eapply implM_bind.
      { pose proof (Hzero g0 file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc_u] in HZ.
        eapply HZ.
        - lia.
        - exact Emode'.
        - lia.
        - exact Hfresh'.
        - exact Hmsg'.
        - exact Houtk'.
        - exact Hsr.
        - exact Hrr.
        - exact Henv'.
        - split.
          { split; [split; [split; [exact Efile| exact Hrel']|]| reflexivity].
            intros g' Eg'. inversion Eg'; subst g'. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
          rewrite Efd. exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr' Hwr).
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros [g1 r] st1 ms1 Hpost1.
      destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          FF1 & fc1 & m2 & Ems & Hfc1 & Henv3 & Hfr3 & Hkp3 & HR1).
      subst ms1. cbn [fst snd] in Henv3, HR1.
      destruct HR1 as (Hok0 & Hokm & Eseek1 & Hwb1 & Eu1 & Hr1 & Edir1 & Ep1 & Ex1 & Esz1 & Hain1 & Hagz1).
      (* the handle at the full relation either way (gz_zero_stmtE: res_w at 0 and at -1) *)
      assert (HX : e0 = gzw r /\ file = addr (g_self g1)
                   /\ gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g1
                   /\ gz_ok g1 /\ fresh_ok g1 /\ msg_ok g1 /\ out_ok g1).
      { destruct Hr1 as [Er|Er].
        - destruct (Hok0 Er) as ([Eax Hgzfx] & Hfreshx & Hmsgx & Houtkx).
          pose proof Hgzfx as [[Hfilex Hrelx] Hokx]. destruct (Hokx g1 eq_refl) as [Hgokx _].
          split; [exact Eax|]. split; [exact Hfilex|]. split; [exact Hrelx|].
          split; [exact Hgokx|]. split; [exact Hfreshx|]. split; [exact Hmsgx| exact Houtkx].
        - destruct (proj1 (Hokm Er)) as ([Eax Hgzfx] & Hfreshx & Hmsgx & Houtkx).
          pose proof Hgzfx as [[Hfilex Hrelx] Hokx]. destruct (Hokx g1 eq_refl) as [Hgokx _].
          split; [exact Eax|]. split; [exact Hfilex|]. split; [exact Hrelx|].
          split; [exact Hgokx|]. split; [exact Hfreshx|]. split; [exact Hmsgx| exact Houtkx]. }
      destruct HX as (Ea0 & Hfile1 & Hrel1' & Hgok1 & Hfresh1 & Hmsg1 & Houtk1).
      subst e0.
      destruct Hwb1 as (Emd1 & Efd1 & Hsr1 & Hsi1 & Hsw1).
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x64)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x64)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      assert (FR1 : rw_cells usegs m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs mm m2 _ _ FR'). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
      cbv beta iota.
      destruct Hr1 as [-> | ->].
      2: {
      (* gz_zero failed (0x17b6c): 0 *)
      change (-1 =? -1) with true. cbv iota. rewrite gret_mret. apply implM_ret.
      zhide sp lo file stack_of. to_epi (symaddr (Symbols.Ubsan.s_gz_write + 0x21c)%Z). unfold zkeep in *.
      destruct (Hsr1 Hsr Hrr) as [Hs1 Hr1'].
      (* 1.4 seek line: skip cleared (seek 0), or still set as on entry (seek 1 both) *)
      assert (Hskz1 : (g_size g1 <> 0 -> g_seek g1 = 0) \/ g_seek g1 = g_seek g).
      { destruct (Z.eqb_spec (g_skip g1) 0) as [Z1|Z1].
        - left. intros _. rewrite Eseek1. first [reflexivity | rewrite Z1; reflexivity].
        - right. rewrite Eseek1, <- Hsk0g, (gz_ok_seek g0 Hok'), (proj2 (Z.eqb_neq _ _) Es).
          first [reflexivity | rewrite (proj2 (Z.eqb_neq _ _) Z1); reflexivity]. }
      apply (EPI g1 st1 m2 0 0); [| exact Hfc1| lia| lia| intros E; exfalso; lia
                                | intros _; split; [exact (proj2 (Hokm eq_refl))| split; [intros C; exfalso; exact (C eq_refl)| split; [exact (Hagz1 eq_refl)| exact Hskz1]]]
                                | reflexivity].
      split.
      { split; [rewrite Edir1; exact Edir|]. split; [lia|]. split; [rewrite Eu0 in Eu; lia|].
        split; [exact Hs1|]. split; [exact Hr1'|].
        split; [intros Hi; exact (Hsi1 (Hsin Hi))| intros Hw; exact (Hsw1 (Hswt Hw))]. }
      split; [exact Henv3|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hfr3 Hspm (fun x H => H)))|].
      split; [exact FR1|].
      split; [exact Hfile1|]. split; [rewrite Efd1; exact Efd|]. split; [rewrite Emd1; exact Emode'|].
      split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1| exact Houtk1]. }
      pose proof (Hain1 eq_refl) as Hain1'.
      change (0 =? -1) with false. cbv iota.
      unfold implM. apply impl_from_evt.
      zstep. zstep. first [if_lit | idtac]. ileave.
      eapply ENTRY; [| exact Hfc1| rewrite (Esz1 Hsz); exact Hsz| exact Hlen0| rewrite Eseek1, (proj2 (Ex1 eq_refl)); reflexivity].
      split.
      { split; [rewrite Edir1; exact Edir|]. split; [lia|].
        split; [rewrite Eu0 in Eu; lia|].
        split; [intros E; exfalso; exact (E Hain1')|].
        split; [intros _ E; exfalso; exact (E Hain1')|]. split; [intros _ E; exfalso; exact (E Hain1')|]. split; [intros Hi; exact (Hsi1 (Hsin Hi))| intros Hw; exact (Hsw1 (Hswt Hw))]. }
      split; [exact Henv3|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hfr3 Hspm (fun x H => H)))|].
      split; [exact FR1|].
      split; [exact Hfile1|]. split; [rewrite Efd1; exact Efd|]. split; [rewrite Emd1; exact Emode'|].
      split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|].
      split; [exact Houtk1|].
      apply (bytes_at_agree usegs mm m2 _ _ Hbf'). intros x Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }

  (* the prologue: the frame (MU saves s6 too), [len] = 0, the alignment check (MU), the size test, gz_init when
     nothing is allocated *)
  pose proof Hf as Hfa. destruct Hfa as [[_ Hrel] _].
  pose proof Hrel as Hrel0. rewrite Hfile in Hrel0.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs Hfields Hmem Hz.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (keep_intro _ Hbf) as KHbf. clear Hbf.
  carve_frame 64%nat Hst0.
  apply (rw_cells_split_CB usegs _ _ [] 64 junk [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold gz_write.
  unfold implM. apply impl_from_evt.
  do 9 zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into mP end.
  unfold keep in KHbf.
  assert (HenvP : forall O, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m mP -> wmono usegs m mP ->
                  mem_inv usegs mP -> env c s mP O (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo).
  { intros O HO HMU HWM HMI. eapply (Lpush c s m mP O sp _ tp lo HO); [rewrite sp_minus by lia; lia| |exact HWM| exact HMI].
    eapply munch_weaken; [| exact HMU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I]. }
  assert (Hrel1 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mP (addr (g_self g)) g).
  { apply (UGzComp.gz_rel_keep addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep (fun r => r)
             m mP g); [exact Hrel0| lia| |].
    - eapply disj_all_keeps; [exact MU| exact WM|]. unfold gz_fp. refine (Forall_impl _ _ Hss_all).
      intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
    - intros bs off ua Esrc Ha. destruct (Hsrc Ha) as [o Eo]. rewrite Eo in Esrc. discriminate Esrc. }
  assert (Hbf0 : bytes_at usegs mP Bf (gz_bytes buf)).
  { eapply bytes_at_transport; [exact KHbf| exact MU|]. cbn. split; [| exact I].
    unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
  assert (Hwi0 : WI 0 g s mP).
  { split.
    { split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact Hsrc|]. split; [exact Hrm|]. split; [exact (fun H => H)|]. split; intros Hx; exact Hx. }
    split; [exact (HenvP _ Henv MU WM Hmi)|].
    split; [exact (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))|].
    split; [exact FR|].
    split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [rewrite Hfile; exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok|].
    split; [exact Houtok| exact Hbf0]. }
  brf Kl.
  - (* len = 0: 0 *)
    assert (El : len = 0) by (first [exact Kl| apply (mod64_int_eq_l _ 0 Kl); lia| lia]).
    ileave. rewrite (proj2 (Z.eqb_eq len 0) El). cbv iota. rewrite gret_mret. apply implM_ret.
    zstep. zstep.
    apply (EPI g s mP 0 0); [exact (WIE _ _ _ _ Hwi0)| exact Hfc| lia| lia| intros _; exact Hwi0
                            | intros E; exfalso; exact (E (eq_sym El))| reflexivity].
  - assert (Hl0 : len <> 0) by (first [exact Kl| intro E; apply Kl; rewrite E; reflexivity| lia]).
    (* MU: s1 := file, the state's alignment check (UBSan), then [len] and [buf] kept and the size test *)
    zstep. zstep. zstep. ubrx1.
    zstep. zstep. zstep. zstep. rewrite sx32_wz by lia. brf Ksz.
    + (* buffers allocated: on at 0x17288 *)
      assert (Hsz : g_size g <> 0) by (intro E; apply Ksz; rewrite E; reflexivity).
      ileave. rewrite (proj2 (Z.eqb_neq _ _) Hl0). cbv iota.
      rewrite (proj2 (Z.eqb_neq _ _) Hsz). rewrite gbind_mbind, gret_mret. apply implM_ret_bind.
      cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply SEEK; [exact Hwi0| exact Hfc| exact Hsz| lia| reflexivity].
    + (* nothing allocated yet: gz_init, then on at 0x16e74 (or 0) *)
      destruct (proj1 Hfresh Ksz) as (Hain0 & Hz0).
      assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
      zstep. zstep. ileave.
      rewrite (proj2 (Z.eqb_neq _ _) Hl0). cbv iota.
      rewrite (proj2 (Z.eqb_eq (g_size g) 0) Ksz). rewrite gbind_mbind.
      eapply implM_bind.
      { eapply (gz_init_stmtE_of usegs gops gret_mret gbind_mbind gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin
                  i_tout dblocks iblocks env frame Hinit g file Ksz Hmode Hain0 Hz0 Hout0 Hmsgok).
        - exact (HenvP _ Henv MU WM Hmi).
        - split; [| reflexivity]. split; [split; [exact Hfile| rewrite Hfile; exact Hrel1]| exact Hok].
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc. }
      intros [g0 r0] st0 ms0 Hpost.
      destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                         F0 & fc0 & m1 & Ems & Hfc0 & Henv1 & Hfr1 & Hkp1 & HR1).
      subst ms0. cbn [fst snd] in Henv1, HR1.
      destruct HR1 as (([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hr0 & Efd0 & Emode0 & Eain0 & Epos0 & Eseek0 & Eskip0
                       & Esrc0 & Edir0 & Esw0) & Herr0).
      subst b0.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x4c)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_write + 0x4c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -64)
                      [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs mP m1 _ _ FR). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g0 eq_refl) as [Hgok1 _].
      assert (Hwi1 : WI 0 g0 st0 m1).
      { split.
        { split; [exact Edir0|]. split; [lia|]. split; [unfold gz_used; rewrite Epos0, Eseek0, Eskip0; lia|].
          split; [intros Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
          split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
          split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|]. split; [intros [o Eo]; exists o; rewrite Esrc0; exact Eo| intros _; exact Esw0]. }
        split; [exact Henv1|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))
                         (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
        split; [exact FR1|].
        split; [exact Hfile1|]. split; [exact Efd0|]. split; [rewrite Emode0; exact Hmode|].
        split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|].
        split; [exact Houtk1|].
        apply (bytes_at_agree usegs mP m1 _ _ Hbf0). intros x Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      cbv beta iota.
      destruct Hr0 as [[-> Hszi] | ->].
      * (* gz_init gave the buffers *)
        change (0 =? -1) with false. cbv iota.
        unfold implM. apply impl_from_evt.
        zstep. zstep. first [if_lit | idtac]. ileave.
        eapply SEEK; [exact Hwi1| exact Hfc0| exact Hszi| lia| exact Eseek0].
      * (* gz_init failed: 0 *)
        change (-1 =? -1) with true. cbv iota. rewrite gret_mret. apply implM_ret.
        zstep. zstep. first [if_lit | idtac]. zstep. zstep.
        apply (EPI g0 st0 m1 0 0); [exact (WIE _ _ _ _ Hwi1)| exact Hfc0| lia| lia| intros E; exfalso; lia
                                  | intros _; split; [exact (proj1 (Herr0 eq_refl))| split; [intros C; exfalso; exact (C eq_refl)| split; [right; exact (proj2 (Herr0 eq_refl))| right; exact Eseek0]]]
                                  | reflexivity].
Qed.

End Write.
