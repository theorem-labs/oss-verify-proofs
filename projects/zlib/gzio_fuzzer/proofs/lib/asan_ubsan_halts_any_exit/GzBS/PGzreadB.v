(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzReadContractsB GzReadKitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** sext.w (addiw rd, rs, 0) of an int. *)
Lemma swrap32_mod : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> bv_swrap 32 (v mod 18446744073709551616 + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma swrap32_add0 : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> bv_swrap 32 (v + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

(** The step's sext.w of the int [v], in either form. *)
Local Ltac sxw v := first [rewrite (swrap32_mod v) by lia | rewrite (swrap32_add0 v) by lia].

(** bltz on a non-negative word: not taken. *)
Lemma lts0_wz : forall v, 0 <= v < 2 ^ 63 -> bv_lts (Z_to_bv 64 v) (Z_to_bv 64 0) = false.
Proof. intros v Hv. rewrite bv_lts_zero_r, unsigned_lit by lia. apply Z.leb_gt. lia. Qed.

Local Ltac fin_lia := first [ lia | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ].

Definition hd4 (have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                reset skip seek err msg : Z) (pad0 pad1 : list byte) (ag : Z) : list cell :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); C4 (wz ag);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].

Section PadAg.
Context {ptr DS IS : Type}.

Lemma pad0_14_again : forall (g : gzst ptr DS IS) pad0, (16 <= length (pad0_14 g pad0))%nat ->
  firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (wz (g_again g)).
Proof.
  intros g pad0 H. unfold pad0_14 in *.
  remember (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 pad0)) as B eqn:EB.
  assert (LB : (length B <= 4)%nat).
  { rewrite EB. destruct (g_mode g =? GZ_READ); [rewrite length_le4; lia| rewrite length_firstn; lia]. }
  rewrite !length_app, length_le4, !length_firstn in H.
  assert (LA : length (firstn 4 pad0) = 4%nat) by (rewrite length_firstn; lia).
  assert (LB' : length B = 4%nat) by lia.
  replace (firstn 4 pad0 ++ B ++ le4 (wz (g_again g)) ++ firstn 4 (skipn 12 pad0))
    with ((firstn 4 pad0 ++ B) ++ (le4 (wz (g_again g)) ++ firstn 4 (skipn 12 pad0))) by (rewrite <- app_assoc; reflexivity).
  pose proof (skipn_app_exact (firstn 4 pad0 ++ B) (le4 (wz (g_again g)) ++ firstn 4 (skipn 12 pad0))) as SE.
  rewrite length_app, LA, LB' in SE. cbn [Nat.add] in SE. rewrite SE.
  pose proof (firstn_app_exact (le4 (wz (g_again g))) (firstn 4 (skipn 12 pad0))) as FE.
  rewrite length_le4 in FE. exact FE.
Qed.

Lemma gz_head_ag : forall (m : mem) (A have nxt pos mode fd path size want inp outp direct how start eof past level
                           strategy reset skip seek err msg : Z) (pad0 pad1 : list byte) (g : gzst ptr DS IS),
  rw_cells bsegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                              reset skip seek err msg (pad0_14 g pad0) pad1) ->
  rw_cells bsegs m A (hd4 have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                          reset skip seek err msg (pad0_14 g pad0) pad1 (g_again g)).
Proof.
  intros m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
         err msg pad0 pad1 g H.
  unfold gz_head in H. unfold hd4. destruct H as [[Hwf Hb] Hw].
  assert (Hlen : (16 <= length (pad0_14 g pad0))%nat).
  { pose proof Hwf as Hwf'. cbn [cells_wf cell_wf] in Hwf'.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    match goal with H : length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat |- _ =>
      rewrite length_firstn, length_skipn in H; lia end. }
  pose proof (pad0_14_again g pad0 Hlen) as Ea.
  cbn [cells_wf cell_wf] in Hwf. rewrite Ea in Hwf.
  cbn [cells_bytes cbytes] in Hb. rewrite Ea in Hb.
  split; [split|].
  - cbn [cells_wf cell_wf]. tauto.
  - cbn [cells_bytes cbytes]. exact Hb.
  - exact Hw.
Qed.

End PadAg.

(** Not reading: the mode is not GZ_READ, or a fatal error with no stall and nothing buffered. *)
Lemma pi_nr2 : forall {ptr DS IS : Type} (g : gzst ptr DS IS), not_reading g = true ->
  g_mode g <> GZ_READ \/ ((g_err g <> 0 /\ g_err g <> -5) /\ g_again g = 0 /\ x_have (g_x g) = 0).
Proof.
  intros ptr DS IS g H. unfold not_reading in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. unfold read_blocked in H. apply andb_true_iff in H. destruct H as [H H3].
    apply andb_true_iff in H. destruct H as [H H2].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H0 H1].
    apply Z.eqb_neq in H0, H1. apply Z.eqb_eq in H2, H3. unfold Z_OK, Z_BUF_ERROR in H0, H1.
    split; [split; assumption| split; assumption].
Qed.

Section Gzread.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzread = 0x8a780.
Hypothesis Hpcr : pc_of FGz_read = 0x8aa18.
(* gzread's frame is 80 (add sp,sp,-80 at 0xa2598).  Its new calls need no
   contract here, being unreachable under this Section: gz_error(Z_OK) at 0xa2680 needs again <> 0 on entry (api_ok's
   gz_er: again = 0); gz_error(Z_STREAM_ERROR) at 0xa272c needs len >= 2^31 (gzread_stmtA: len < 2^31);
   __errno_location / strerror / gz_error(Z_ERRNO) at 0xa26d4 / 0xa26ec / 0xa2700 need again <> 0 after gz_read
   (gz_read_stmtA's post: rd_after, so gz_er, so again = 0). *)
Hypothesis Hstk_r : 80 + stack_of FGz_read <= stack_of FGzread.
Hypothesis Hstk_rt : 80 + RT_STACK <= stack_of FGzread.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
(* B twin: the both image's UBSan arm checks the handle's alignment; every owned block is 16-aligned
. *)
Hypothesis Halign : law_owned_align addr env.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis CLSP : law_client_sp client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Hypothesis Hcr0 : 0 <= cr_of FGzread.
Hypothesis Hfk_r : (fk_of FGz_read <= fk_of FGzread)%nat.
Hypothesis Hcr_r : cr_of FGz_read <= cr_of FGzread.
Variable lv_of : gz_fn -> nat.
Hypothesis Hlv_r : (lv_of FGz_read <= lv_of FGzread)%nat.
Hypothesis READC : gz_read_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                     client cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.

(** 1.4: errno's cell at any env at tp = TP_A, and below lo (law_errno_cellA). *)
Lemma rd_eca : forall c0 s0 m0 O0 sp0 tp0 lo0, env c0 s0 m0 O0 sp0 tp0 lo0 -> tp0 = wz TP_A -> errno_cellA m0.
Proof using law_errno_cellA.
  intros c0 s0 m0 O0 sp0 tp0 lo0 E0 Htp0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp0) as ([e0 Er0] & _).
  exists e0. assert (ETP0 : bv_unsigned tp0 = TP_A) by (rewrite Htp0; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

Lemma rd_elo : forall c0 s0 m0 O0 sp0 tp0 lo0, env c0 s0 m0 O0 sp0 tp0 lo0 -> tp0 = wz TP_A -> TP_A + -160 <= lo0.
Proof using law_errno_cellA.
  intros c0 s0 m0 O0 sp0 tp0 lo0 E0 Htp0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp0) as (_ & _ & Hlo0 & _).
  assert (ETP0 : bv_unsigned tp0 = TP_A) by (rewrite Htp0; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo0. exact Hlo0.
Qed.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation atf := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rd_ok := (GzReadContracts.rd_ok rd_eof).
Local Notation rd_buf := (GzReadContracts.rd_buf bsegs client).
Local Notation rd_arr := (GzReadContracts.rd_arr bsegs).

(** gzread's result predicate ([gzread_stmtA]'s, word for word). *)
Definition rd_R (f : option G) (file Bf len : Z) : option G * Z * list Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => rapi f len file (fst r) s' m' a0' /\ rd_ok (fst (fst r)) s'
                     /\ bytes_at bsegs m' Bf (gz_bytes (snd r)) /\ rd_arr m' Bf len /\ pot_keep f (fst (fst r))
                     /\ errno_cellA m'.

(** gzread's post at runtime state [Σ'] (the call's [gz_post] and [rt_after]). *)
Definition rd_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file Bf len : Z) (r : option G * Z * list Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
               ((Bf, Bf + len) :: ERRNO_IV) [] (fun r => owned (fst (fst r))) (rd_R f file Bf len) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The model's value after gz_read: -1 when nothing was read and err is fatal, else the count. *)
Definition rd_rv (g1 : G) (got : list Z) : Z :=
  if (zlen got =? 0) && negb ((g_err g1 =? 0) || (g_err g1 =? -5)) then -1 else zlen got.

(** The epilogue at 0xa1600 (a0 := (int) s1; ra, s0..s2 back; the frame popped; the return), at runtime state [Σ']
    from memory [m2], whose frame cells are the entry's. *)
Lemma rd_exit : forall (f : option G) (file Bf len v : Z) (r : option G * Z * list Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 y1 y2 y3 y4 y5 y6 y7 y8 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst (fst r))) (wz (bv_unsigned sp + -80)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst (fst r))) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst (fst r))))%nat ->
  frame c s s2' m m2 sp ((Bf, Bf + len) :: ERRNO_IV) ->
  rw_cells bsegs m2 (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -80) ->
  - 2 ^ 31 <= v < 2 ^ 31 -> rd_R f file Bf len r s2' m2 (wz v) ->
  frm0 fc -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (rd_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file Bf len r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz v) y1 a0 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x8a930) fc None m2 (seg_rom bsegs)).
Proof using Hlv_r lv_of Hfk_r fk_of Hlaws client.
  intros f file Bf len v r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 y1 y2 y3 y4
         y5 y6 y7 y8 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk Hv HR Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  zstep. sxw v.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs32; lia| rewrite Hs32; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL, a handle not reading, or a fatal error: -1, through the epilogue. *)
Lemma gzread_wexit : forall (f : option G) (file Bf len : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  atf f file s m a0 -> rd_buf c s m sp Bf len -> rd_ok f s -> 0 <= len < 2 ^ 31 ->
  lo <= bv_unsigned sp - stack_of FGzread -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g -> not_reading g = true) ->
  evt bsegs (rd_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file Bf len (f, -1, []) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 (wz Bf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x8a780 m).
Proof using Hlv_r lv_of Hfk_r fk_of AF Hzri Hzrd CLAWS Hlaws Halign Hstk_rt law_errno_cellA.
  intros f file Bf len ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hbuf Hrok Hlen Hlo Hfc HART Hcall Hapi Hnr.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof CLAWS as (_ & _ & Lcstk).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  pose proof Hbuf as (HBf0 & HBf63 & Hclb & bs & Hbl & Hbs).
  pose proof (Lcstk c s m _ sp tp lo Bf len Henv Hclb) as HBfs.
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hbs) as Kbs. clear Hbs.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mf end.
  unfold keep in Kf, Kenv, KART, Kbs.
  assert (HART0 : ART RT Σ mf).
  { apply (af_frame RT AF Σ m mf (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m mf).
  { apply (disj_all_keeps bsegs _ _ m mf MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned f)) m mf).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m mf (owned f) sp (wz (bv_unsigned sp + -80)) tp lo Kenv ltac:(rewrite Esp; lia) MUo WM
                ltac:(assumption)) as Henv1.
  destruct (Lown c s m mf (owned f) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  pose proof (Lmono c s s m mf sp sp [] ((Bf, Bf + len) :: ERRNO_IV) Hfr0 ltac:(lia) (fun x _ => I)) as Hfr0'.
  (* 1.4: errno's cell at mf (law_errno_cellA at the pushed env) *)
  pose proof (rd_eca _ _ _ _ _ _ _ Henv1 Htp) as Hec0.
  assert (Hstk0 : stk bsegs mf lo (bv_unsigned sp + -80)) by exact Hst.
  assert (Harr0 : rd_arr mf Bf len).
  { exists bs. split; [exact Hbl|]. eapply u8arr_transport; [exact Kbs| exact MU| exact WM|]. rewrite Hbl.
    cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Hnil0 : bytes_at bsegs mf Bf (gz_bytes [])) by (unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia).
  pose proof (af_client_consts RT AF Σ mf HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. if_lit.
    eapply (rd_exit None 0 Bf len (-1) (None, -1, []) Σ).
    - exact Kenv.
    - exact Henv1.
    - exact Htp.
    - exact Hlive.
    - exact Hcl.
    - exact Hcf.
    - exact Hbd.
    - exact Hfr0'.
    - exact FR.
    - exact HART0.
    - assumption.
    - exact Hstk0.
    - lia.
    - split; [| split; [intros g E; discriminate E| split; [exact Hnil0| split; [exact Harr0| split; [apply pot_keep_refl| exact Hec0]]]]].
      split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [cbn; lia| split; [apply gz_step_same; lia| intros g E; discriminate E]].
    - exact Hfc.
    - lia.
    - unfold USTACK_TOP in Htop; lia. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m mf file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  apply gz_head_ag in Hhead. unfold hd4 in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ mf _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ mf _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc mf (addr (g_self g) + 24). rd Hacc mf (addr (g_self g) + 120). rd Hacc mf (addr (g_self g) + 76).
  rd Hacc mf (addr (g_self g)).
  hb (addr (g_self g) + 24). hb (addr (g_self g) + 120). hb (addr (g_self g) + 76). hb (addr (g_self g)).
  pose proof (pi_nr2 g (Hnr g eq_refl)) as Hnr2.
  assert (HRg : rd_R (Some g) (addr (g_self g)) Bf len (Some g, -1, []) s mf (wz (-1))).
  { split; [| split; [exact Hrok| split; [exact Hnil0| split; [exact Harr0| split; [apply pot_keep_refl| exact Hec0]]]]].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|].
    split; [cbn; lia| split; [apply gz_step_same; lia| exact Hapi]]. }
  (* li s0,-1; beqz a0: a handle *)
  zstep. zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo ltac:(first [exact Kenv | exact (proj1 Kenv)])) as Fal;
    cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  (* the shadow base; the check on mode passes; the mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  - (* not reading: -1 *)
    eapply (rd_exit (Some g) (addr (g_self g)) Bf len (-1) (Some g, -1, []) Σ).
    all: first [exact Kenv | exact Henv1 | exact Hfr0' | exact FR | exact HART0 | exact Hstk0 | exact HRg
               | assumption | lia | (unfold USTACK_TOP in Htop; lia)].
  - (* reading: a fatal error, no stall, nothing buffered: -1 *)
    apply mod64_int_eq_l in K2; [|lia|lia].
    assert (He : g_err g <> 0 /\ g_err g <> -5 /\ g_again g = 0 /\ x_have (g_x g) = 0)
      by (destruct Hnr2 as [Hn|Hn]; [unfold GZ_READ in Hn; lia| tauto]).
    destruct He as (He0 & He5 & Hag & Hhv).
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
    zstep. rewrite sx32_wz by lia.
    zstep. zstep. zstep. brf K4.
    1: { exfalso. fin_lia. }
    zstep. brf K5.
    1: { exfalso. fin_lia. }
    zstep. zstep. zstep. zstep. first [if_lit | br K6].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K7.
    1: { exfalso. fin_lia. }
    zstep. zstep. zstep. zstep. first [if_lit | br K8].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K9.
    2: { exfalso. fin_lia. }
    eapply (rd_exit (Some g) (addr (g_self g)) Bf len (-1) (Some g, -1, []) Σ).
    all: first [exact Kenv | exact Henv1 | exact Hfr0' | exact FR | exact HART0 | exact Hstk0 | exact HRg
               | assumption | lia | (unfold USTACK_TOP in Htop; lia)].
Qed.

(** At gz_read's entry (ASan 0xa1674, the call at 0xa15dc returning to 0xa15e0): the machine state, and what the rest
    of the walk needs of memory [m1]. *)
Definition rd_w1 (g : G) (s : St) (m : mem) (c : Cl) (lo Bf len : Z) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (a3 a4 a5x : word),
    ms = entry_st (wz 0x8a88c) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (-1)) (wz (addr (g_self g) + 120))
           (wz (addr (g_self g))) (wz Bf) (wz len) a3 a4 a5x a6 a7 (wz (addr (g_self g) + 76)) (wz (addr (g_self g)))
           (wz 2147450880) (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) (wz ((addr (g_self g) + 76) ≫ 3 + 2147450880))
           s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x8aa18 m1
    /\ env c s m1 (owned (Some g)) (wz (bv_unsigned sp + -80)) tp lo
    /\ frame c s s m m1 sp [] /\ munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 /\ wmono bsegs m m1
    /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -80)
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ gzf s m1 (addr (g_self g)) (Some g).

(** From gzread's entry to gz_read's, for a reading handle without a fatal error. *)
Lemma gzread_w1 : forall (g : G) (Bf len : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  atf (Some g) (addr (g_self g)) s m a0 -> 0 <= len < 2 ^ 31 ->
  lo <= bv_unsigned sp - stack_of FGzread -> ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok (Some g) ->
  g_mode g = GZ_READ -> ((g_err g = 0 \/ g_err g = -5) \/ g_again g <> 0 \/ x_have (g_x g) <> 0) ->
  evt bsegs (rd_w1 g s m c lo Bf len Σ ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 (wz Bf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x8a780 m).
Proof using Hlv_r lv_of Hfk_r fk_of AF Hzri Hzrd Hlaws Halign client Hstk_rt.
  intros g Bf len ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hlen Hlo HART Hcall Hapi Hm Herr.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv.
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo ltac:(first [exact Kenv | exact (proj1 Kenv)])) as Fal;
    cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mf end.
  unfold keep in Kf, Kenv, KART.
  assert (HART0 : ART RT Σ mf).
  { apply (af_frame RT AF Σ m mf (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m mf).
  { apply (disj_all_keeps bsegs _ _ m mf MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m mf).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m mf (owned (Some g)) sp (wz (bv_unsigned sp + -80)) tp lo Kenv ltac:(rewrite Esp; lia) MUo
                WM ltac:(assumption)) as Henv1.
  destruct (Lown c s m mf (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  assert (Hstk0 : stk bsegs mf lo (bv_unsigned sp + -80)) by exact Hst.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m mf _ g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[_ Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  apply gz_head_ag in Hhead. unfold hd4 in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ mf _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ mf _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (af_client_consts RT AF Σ mf HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  rd Hacc mf (addr (g_self g) + 24). rd Hacc mf (addr (g_self g) + 120). rd Hacc mf (addr (g_self g) + 76).
  rd Hacc mf (addr (g_self g)).
  hb (addr (g_self g) + 24). hb (addr (g_self g) + 120). hb (addr (g_self g) + 76). hb (addr (g_self g)).
  assert (Hag0 : g_again g = 0).
  { pose proof (proj2 (proj2 (Hapi g eq_refl)) Hm) as Her.
    repeat (match type of Her with _ /\ _ => destruct Her as [_ Her] end). exact Her. }
  unfold GZ_READ in Hm.
  (* li s1,-1; beqz a0: a handle *)
  all: zstep. all: zstep. all: br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  all: zstep. all: zstep. all: brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  (* the shadow base; the check on mode passes; the mode is GZ_READ *)
  all: (zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; first [if_lit | br K1]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: (zstep; zstep; zstep; br K2).
  (* the check on err passes *)
  all: (zstep; zstep; zstep; zstep; zstep; first [if_lit | br K3]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: (zstep; zstep; zstep).
  destruct (Z.eq_dec (g_err g) (-5)) as [E5|N5];
  [ (rewrite E5; if_lit)
  | destruct (Z.eq_dec (g_err g) 0) as [E0|N0];
    [ (rewrite E0; if_lit; zstep; if_lit)
    | (brf K4; try (exfalso; fin_lia); zstep; brf K5; try (exfalso; fin_lia);
       assert (Hhv : x_have (g_x g) <> 0)
         by (destruct Herr as [[E|E]|[E|E]]; [exfalso; lia | exfalso; lia | exfalso; lia | exact E]);
       zstep; zstep; zstep; zstep; first [if_lit | br K6];
       zstep; rewrite sx32_wz by lia;
       zstep; brf K7; try (exfalso; fin_lia);
       zstep; zstep; zstep; zstep; first [if_lit | br K8];
       zstep; rewrite sx32_wz by lia;
       zstep; brf K9; try (exfalso; fin_lia)) ] ].
  (* at 0xa2654: the shadow byte of again, again, no stall *)
  all: (zstep; zstep; zstep; zstep; first [if_lit | br K10]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: (zstep; brf K11).
  all: try (exfalso; fin_lia).
  (* len < 0 is false; gz_read(state, buf, len) *)
  all: zstep. all: rewrite (lts0_wz len) by lia; cbv iota.
  all: zstep. all: zstep.
  all: apply evt_done; do 4 eexists; split; [reflexivity|].
  all: split; [exact Henv1|]. all: split; [exact Hfr0|]. all: split; [exact MU|]. all: split; [exact WM|].
  all: split; [assumption|]. all: split; [exact HART0|]. all: split; [exact Hstk0|]. all: split; [exact FR| exact Hf0].
Qed.

(** From gz_read's return (0xa15e0) to gzread's: nothing read with a fatal error (err re-read) gives -1, else the
    count, through the epilogue.  The facts are gz_read's post, taken apart. *)
Lemma gzread_w2 : forall (g g1 : G) (got : list Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s' : St) (m m1 m2 : mem) (lo Bf len : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  env c s' m2 (owned (Some g1)) (wz (bv_unsigned sp + -80)) tp lo ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (Some g1)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (Some g1)))%nat ->
  frame c s s m m1 sp ((Bf, Bf + len) :: ERRNO_IV) ->
  frame c s s' m1 m2 (wz (bv_unsigned sp + -80)) ((Bf, Bf + len) :: ERRNO_IV) ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (Bf + len <= lo \/ bv_unsigned sp <= Bf) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -80) ->
  gzf s' m2 (addr (g_self g)) (Some g1) -> gz_er (Some g1) -> rd_ok (Some g1) s' ->
  bytes_at bsegs m2 Bf (gz_bytes got) -> g_mode g1 = GZ_READ -> gz_used g1 <= gz_used g + len -> zlen got <= len ->
  rd_arr m2 Bf len -> g_fd g1 = g_fd g -> x_pos (g_x g) <= x_pos (g_x g1) ->
  g_mode g = GZ_READ -> 0 <= len < 2 ^ 31 ->
  frm0 fc -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (rd_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g)) Bf len
               (Some g1, rd_rv g1 got, got) s')
    (MS (mkR (wz 0x8a88c) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (-1)) (wz (addr (g_self g) + 120))
             (wz (zlen got)) a1 a2 a3 a4 a5 a6 a7 (wz (addr (g_self g) + 76)) (wz (addr (g_self g)))
             (wz 2147450880) (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880))
             (wz ((addr (g_self g) + 76) ≫ 3 + 2147450880)) s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x8a88c)) fc None m2 (seg_rom bsegs)).
Proof using Hlv_r lv_of Hfk_r fk_of AF Hlaws client law_errno_cellA.
  intros g g1 got Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 m2 lo Bf len t0 t1 t2 a1 a2 a3 a4
         a5 a6 a7 t3 t4 t5 t6 F fc Henv0 Htp Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr1 Hfr2 FR HBfs HART2 Hmi2 Hstk2 Hgf2 Her1 Hrok1
         Hb2 Hm1 Hused Hgl Hall Hfd1 Hp1 Hm Hlen Hfc Hlo Hsp63.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  (* 1.4: errno's cell below lo, and at m2 (law_errno_cellA) *)
  pose proof (rd_elo _ _ _ _ _ _ _ Henv0 Htp) as ELO.
  pose proof (rd_eca _ _ _ _ _ _ _ Henv2 Htp) as Hec2.
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  replace (ret_pc (wz 567436)) with (wz 567436) by (apply bv_eq; vm_compute; reflexivity).
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    change (Z.of_nat 80) with 80 in Hx.
    eapply Labove; [exact Hfr2| rewrite Hs32; lia|]. unfold ERRNO_IV. cbn [outside].
    split; [lia| split; [lia| exact I]]. }
  assert (Hfr12 : frame c s s' m m2 sp ((Bf, Bf + len) :: ERRNO_IV)).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ _ _ Hfr2 ltac:(rewrite Hs32; lia) (fun x H => H))). }
  clear FR Hfr1 Hfr2.
  assert (Hz0 : 0 <= zlen got) by (unfold zlen; lia).
  assert (HR : forall v, v = rd_rv g1 got ->
                 rd_R (Some g) (addr (g_self g)) Bf len (Some g1, rd_rv g1 got, got) s' m2 (wz v)).
  { intros v ->. split.
    - split; [split; [rewrite gzw_wz; reflexivity| exact Hgf2]|].
      split; [unfold rd_rv; destruct (_ && _); cbn [fst snd]; lia|].
      split; [|exact (pf_api_read g1 Her1 Hm1)].
      split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1|]].
      split; [eapply Z.le_trans; [exact Hused| apply Z.add_le_mono_r, Z.le_max_r]| lia].
    - split; [exact Hrok1|]. split; [exact Hb2| split; [exact Hall|]]. split; [| exact Hec2].
      intros ga gb E1 E2. cbn [fst] in E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Hm1; exact (eq_sym Hm)|].
      intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw. }
  pose proof Hgf2 as Hgf2'. destruct Hgf2' as [[Hfa Hrela] Hoka]. cbn in Hfa.
  destruct (Hoka g1 eq_refl) as [Hgoka [Hnza Hhia]]. unfold GZ_STATE_SIZE in Hhia. gz_ok_parts Hgoka.
  destruct Hrela as (nx & ip & op & st & sk & ni' & no' & ti' & to' & hw & eo & pa & rs & ao' & q0 & q1 & r1 & r2 &
                     Hh & _).
  apply gz_head_ag in Hh. unfold hd4 in Hh.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ')) by (rewrite Hfa; inversion Hlive2; assumption).
  pose proof (af_acc_live RT AF Σ' m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ' m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m2 (addr (g_self g) + 120). hb (addr (g_self g) + 120).
  rd Hacc m2 (addr (g_self g) + 76). hb (addr (g_self g) + 76).
  assert (Hag1 : g_again g1 = 0).
  { pose proof (Her1 g1 eq_refl Hm1) as Her.
    repeat (match type of Her with _ /\ _ => destruct Her as [_ Her] end). exact Her. }
  (* mv s0,a0; sext.w a0,a0; bnez a0 *)
  zstep. zstep. sxw (zlen got).
  zstep. brf K.
  1: { (* something read: the count *)
    assert (Ek : zlen got <> 0)
      by (first [ (intros E; apply K; rewrite E; reflexivity) | (intros E; rewrite E in K; fin_lia) ]).
    eapply (rd_exit (Some g) (addr (g_self g)) Bf len (zlen got) (Some g1, rd_rv g1 got, got) Σ').
    all: first [exact Henv0 | exact Henv2 | exact Hfr12 | exact FR2 | exact HART2 | exact Hstk2
               | exact (HR (zlen got) ltac:(unfold rd_rv; rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity))
               | assumption | lia]. }
  (* nothing read: err re-read behind its check *)
  try (apply mod64_int_eq_l in K; [|lia|lia]).
  zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2.
  2: (zstep; zstep; zstep; brf K3).
  2: { (* a fatal error: -1 *)
    assert (E0 : g_err g1 <> 0) by (intros E; apply K2; rewrite E; reflexivity).
    assert (E5 : g_err g1 <> -5)
      by (intros E; apply K3; rewrite E; first [reflexivity | vm_compute; reflexivity]).
    eapply (rd_exit (Some g) (addr (g_self g)) Bf len (-1) (Some g1, rd_rv g1 got, got) Σ').
    all: first [exact Henv0 | exact Henv2 | exact Hfr12 | exact FR2 | exact HART2 | exact Hstk2
               | exact (HR (-1) ltac:(unfold rd_rv; rewrite K, (proj2 (Z.eqb_neq _ _) E0),
                                                   (proj2 (Z.eqb_neq _ _) E5); reflexivity))
               | assumption | lia]. }
  (* err = 0 or Z_BUF_ERROR: again is re-read behind its check, then the count 0 *)
  all: (zstep; zstep; first [if_lit | br K4]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: (zstep; brf K5).
  all: try (exfalso; fin_lia).
  all: (zstep; zstep).
  all: (assert (Herr' : g_err g1 = 0 \/ g_err g1 = -5) by (first [ (left; fin_lia) | (right; fin_lia) ]);
        eapply (rd_exit (Some g) (addr (g_self g)) Bf len 0 (Some g1, rd_rv g1 got, got) Σ');
        first [exact Henv0 | exact Henv2 | exact Hfr12 | exact FR2 | exact HART2 | exact Hstk2
              | exact (HR 0 ltac:(unfold rd_rv; rewrite K; destruct Herr' as [E|E]; rewrite E; reflexivity))
              | assumption | lia]).
Qed.

Theorem gzread_okA : gzread_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                       frame client cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof using READC Hlv_r Hcr_r Hfk_r Hcr0 Hnobs AF Hzri Hzrd CLSP CLAWS Hlaws Halign Hstk_rt Hstk_r Hpcr Hpc gbind_mbind gret_mret law_errno_cellA.
  unfold gzread_stmtA, gz_contract_A, call_contract_A. intros f file Bf len Hlen Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (Hat & Ha1 & Ha2 & Hbuf & Hrok & Hhome & _). subst a1 a2.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  unfold gzread.
  assert (Hexit : (forall g, f = Some g -> not_reading g = true) ->
                  implMA bsegs node nstep obsF (gret gops (f, -1, [])) s
                    (fun r s' cf' => exists Σ' : rts RT,
                       ASTA RT Σ' (fun _ => True)
                         (rd_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file Bf len r s') cf'
                       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGzread <= rt_credit RT Σ'
                       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzread)%nat
                       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned (fst (fst r)))) cf).
  { intros Hn. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (rd_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file Bf len (f, -1, []) s) cf Hms
             HAp).
    - intros ms <-. exact (gzread_wexit f file Bf len ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                             s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hbuf Hrok Hlen Hlo Hfc HART Hcall Hapi
                             Hn).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]]]]. }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  destruct (not_reading g) eqn:Enr; [apply Hexit; intros g' E; inversion E; subst g'; exact Enr|].
  destruct (pi_reading g Enr) as [Hm Herr0].
  assert (Hag0 : g_again g = 0).
  { pose proof (proj2 (proj2 (Hapi g eq_refl)) Hm) as Her.
    repeat (match type of Her with _ /\ _ => destruct Her as [_ Her] end). exact Her. }
  assert (HRU : read_unstall gops g = gret gops g) by (unfold read_unstall; rewrite Hag0; reflexivity).
  cbv iota.
  rewrite HRU, gbind_mbind, gret_mret.
  assert (Hml : forall (k : G -> M St (option G * Z * list Z)), mbind (mret g) k = k g) by (intros k; reflexivity).
  rewrite Hml. cbv beta.
  destruct (Z.gtb_spec len INT_MAX) as [Hgt|_]; [unfold INT_MAX in Hgt; lia|]. cbv iota.
  rewrite gbind_mbind.
  destruct Hat as [Hf Ha0]. pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file.
  pose proof Hbuf as (HBf0 & HBf63 & Hclb & bs & Hbl & Hbs).
  pose proof CLAWS as (_ & _ & Lcstk).
  pose proof (Lcstk c s m _ sp tp lo Bf len Henv0 Hclb) as HBfs.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (rd_w1 g s m c lo Bf len Σ ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc) cf Hms HAp).
  - intros ms <-. exact (gzread_w1 g Bf len ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                           s11 t3 t4 t5 t6 F fc m c s lo Σ Henv (conj Hf Ha0) Hlen Hlo HART Hcall Hapi Hm (pi_unblocked g Herr0)).
  - intros ms' c' (m1 & a3' & a4' & a5' & -> & Henv1 & Hfr1 & MU1 & WM1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1) HA1.
    rewrite <- Hpcr in HA1.
    pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                         & Lcsep & Lcw).
    pose proof (Lmono c s s m m1 sp sp [] ((Bf, Bf + len) :: ERRNO_IV) Hfr1 ltac:(lia) (fun x _ => I)) as Hfr1'.
    (* the caller's buffer at m1, at gz_read's sp *)
    assert (Hbuf1 : rd_buf c s m1 (wz (bv_unsigned sp + -80)) Bf len).
    { split; [exact HBf0|]. split; [exact HBf63|]. split; [apply (CLSP c s sp _ Bf len Hclb); rewrite Esp; lia|].
      exists bs. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. rewrite Hbl.
      cbn [disjoint_from]. split; [lia| exact I]. }
    (* where it lives, at gz_read's sp: a client chunk, or the stack above gzread's sp, so above gz_read's *)
    assert (Hhome1 : buf_homeA cl_live c (wz (bv_unsigned sp + -80)) Bf len).
    { intros Hn. destruct (Hhome Hn) as [Hl|Hs]; [left; exact Hl| right; rewrite Esp; lia]. }
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    + exact (READC g (addr (g_self g)) Bf len Hlen Hroom).
    + split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    + cbv beta. split; [split; [split; [exact Hf1| reflexivity]| split; [exact Hm| split; [exact (api_er (Some g) Hapi)
                                                                                     | exact Hrok]]]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Hbuf1| split; [exact Hhome1| exact (rd_eca _ _ _ _ _ _ _ Henv1 Htp)]].
    + exact (bs_push RT AF Σ m m1 (bv_unsigned sp + -80) (bv_unsigned sp) [(Bf, len)] HART MU1 ltac:(lia) HBs).
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART1.
    + split; [rewrite Esp; exact Hstk1|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK; lia|].
      split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp. lia.
    + lia.
    + lia.
    + lia.
    + exact HA1.
    + intros [g1 got] s' cf' (Σ' & HA2 & Hfrs' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
      cbv beta iota zeta.
      assert (Hag1 : g_again g1 = 0).
      { destruct (D_defs.ASTA_unpack RT Σ' _ _ cf' HA2) as (ms0 & [Hpost _] & _).
        destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                           -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & _ & HR2).
        destruct HR2 as (Eb0 & (Hgf2 & Her1 & Hrok1) & Hb2 & Hm1 & _).
        pose proof (Her1 g1 eq_refl Hm1) as Her.
        repeat (match type of Her with _ /\ _ => destruct Her as [_ Her] end). exact Her. }
      rewrite Hag1.
      replace (negb (0 =? 0)) with false by reflexivity. rewrite andb_false_r. cbv iota.
      replace (if (zlen got =? 0) && negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR))
               then gret gops (Some g1, -1, got) else gret gops (Some g1, zlen got, got))
        with (gret gops (Some g1, rd_rv g1 got, got))
        by (unfold rd_rv, Z_OK, Z_BUF_ERROR; destruct (_ && _); reflexivity).
      rewrite gret_mret.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
               (rd_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g)) Bf len
                  (Some g1, rd_rv g1 got, got) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
      * intros ms2 [Hpost Haft].
        destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                           -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & _ & HR2).
        destruct HR2 as (Eb0 & (Hgf2 & Her1 & Hrok1) & Hb2 & Hm1 & Hused & Hgl & Hall & Hfd1 & Hp1 & _).
        cbn [fst snd] in *. subst b0.
        destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp in Hstk2.
        change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
        change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
        exact (gzread_w2 g g1 got Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 m2 lo Bf len
                 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 Henv0 Htp Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr1' Hfr2 FR1 HBfs
                 HART2 Hmi2 Hstk2 Hgf2 Her1 Hrok1 Hb2 Hm1 Hused Hgl Hall Hfd1 Hp1 Hm Hlen Hfc2 ltac:(lia) Hsp63).
      * intros c'' H. destruct (asta_unpin RT Σ' (fun _ => True) _ _ c'' H) as [HA' _].
        exists Σ'. split; [exact HA'| split; [exact Hfrs'| split; [lia| split; [exact Hsp0'| split; [exact Hvs'| split; [lia| exact Hlk']]]]]].
Qed.

End Gzread.
