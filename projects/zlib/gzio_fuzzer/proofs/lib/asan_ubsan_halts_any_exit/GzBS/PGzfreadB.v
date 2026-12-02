(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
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

(** 64-bit divu of in-range values (plain GzR.RApi's [rap_divu]). *)
Lemma fr_divu : forall a b : Z, 0 <= a < 2^64 -> 0 < b < 2^64 -> mul_div M_DIVU (wz a) (wz b) = wz (a / b).
Proof.
  intros a b Ha Hb. unfold mul_div. rewrite (unsigned_lit b) by lia.
  replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  assert (H1 : 0 <= a / b) by (apply Z.div_pos; lia).
  assert (H2 : a / b <= a) by (apply Z.div_le_upper_bound; nia).
  apply bv_eq. rewrite bv_divu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

(** mulhu of a product below 2^31: no overflow (plain GzR.RApi's [rap_mulhu0]). *)
Lemma fr_mulhu0 : forall a b, 0 <= a -> 0 <= b -> a * b < 2^31 -> Z.b2z (0 <? Z.shiftr (a * b) 64) = 0.
Proof.
  intros a b Ha Hb Hab. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by nia. reflexivity.
Qed.

(** B twin: mulhu's high word of a small product is 0 (B tests it without A's snez). *)
Lemma fr_mulhu0b : forall a b, 0 <= a -> 0 <= b -> a * b < 2^31 -> Z.shiftr (a * b) 64 = 0.
Proof. intros a b Ha Hb Hab. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. nia. Qed.

Section Gzfread.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzfread = 0x8af70.
Hypothesis Hpcr : pc_of FGz_read = 0x8aa18.
(* gzfread's frame is 64 (add sp,sp,-64 at 0xa3138).  Its new gz_error
   calls need no contract here, being unreachable under this Section: gz_error(Z_OK) at 0xa3218 needs again <> 0
   (api_ok's gz_er: again = 0); gz_error(Z_STREAM_ERROR) at 0xa3264 needs size * nitems to overflow 64 bits
   (gzfread_stmtA: size, nitems < 2^31). *)
Hypothesis Hstk_r : 64 + stack_of FGz_read <= stack_of FGzfread.
Hypothesis Hstk_rt : 64 + RT_STACK <= stack_of FGzfread.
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
Hypothesis Hcr0 : 0 <= cr_of FGzfread.
Hypothesis Hfk_r : (fk_of FGz_read <= fk_of FGzfread)%nat.
Hypothesis Hcr_r : cr_of FGz_read <= cr_of FGzfread.
Variable lv_of : gz_fn -> nat.
Hypothesis Hlv_r : (lv_of FGz_read <= lv_of FGzfread)%nat.
Hypothesis READC : gz_read_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                     client cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.

(** 1.4: errno's cell at any env at tp = TP_A, and below lo (law_errno_cellA). *)
Lemma fr_eca : forall c0 s0 m0 O0 sp0 tp0 lo0, env c0 s0 m0 O0 sp0 tp0 lo0 -> tp0 = wz TP_A -> errno_cellA m0.
Proof using law_errno_cellA.
  intros c0 s0 m0 O0 sp0 tp0 lo0 E0 Htp0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp0) as ([e0 Er0] & _).
  exists e0. assert (ETP0 : bv_unsigned tp0 = TP_A) by (rewrite Htp0; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

Lemma fr_elo : forall c0 s0 m0 O0 sp0 tp0 lo0, env c0 s0 m0 O0 sp0 tp0 lo0 -> tp0 = wz TP_A -> TP_A + -160 <= lo0.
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

(** gzfread's result predicate ([gzfread_stmtA]'s, word for word, with [n] for [size * nitems]). *)
Definition fr_R (f : option G) (file Bf n : Z) : option G * Z * list Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => rapi f n file (fst r) s' m' a0' /\ rd_ok (fst (fst r)) s'
                     /\ bytes_at bsegs m' Bf (gz_bytes (snd r)) /\ rd_arr m' Bf n /\ pot_keep f (fst (fst r))
                     /\ errno_cellA m'.

(** gzfread's post at runtime state [Σ'] (the call's [gz_post] and [rt_after]). *)
Definition fr_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file Bf n : Z) (r : option G * Z * list Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
               ((Bf, Bf + n) :: ERRNO_IV) [] (fun r => owned (fst (fst r))) (fr_R f file Bf n) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

Lemma fr_blk : forall g : G, not_reading g = true ->
  g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5 /\ x_have (g_x g) = 0).
Proof.
  intros g H. unfold not_reading in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. apply negb_true_iff in H. apply Z.eqb_neq in H. exact H.
  - right. unfold read_blocked in H. apply andb_true_iff in H. destruct H as [H H3].
    apply andb_true_iff in H. destruct H as [H H2]. apply negb_true_iff in H. apply orb_false_iff in H.
    destruct H as [H1 H4]. apply Z.eqb_neq in H1, H4. apply Z.eqb_eq in H3.
    unfold Z_OK, Z_BUF_ERROR in H1, H4. split; [exact H1| split; [exact H4| exact H3]].
Qed.

Lemma fr_4runs : forall (X Y C Z : list byte), length X = 4%nat -> length Y = 4%nat -> length C = 4%nat ->
  firstn 4 (skipn 8 (X ++ Y ++ C ++ Z)) = C.
Proof.
  intros X Y C Z LX LY LC.
  destruct X as [|x0 [|x1 [|x2 [|x3 [|]]]]]; try discriminate LX.
  destruct Y as [|y0 [|y1 [|y2 [|y3 [|]]]]]; try discriminate LY.
  destruct C as [|c0 [|c1 [|c2 [|c3 [|]]]]]; try discriminate LC.
  reflexivity.
Qed.

Lemma fr_pad0_again : forall (g : G) (pad0 : list byte), (16 <= length pad0)%nat ->
  firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (wz (g_again g)).
Proof.
  intros g pad0 L. unfold pad0_14. apply fr_4runs.
  - rewrite length_firstn; lia.
  - destruct (g_mode g =? GZ_READ); [apply length_le4| rewrite length_firstn, length_skipn; lia].
  - apply length_le4.
Qed.

Lemma fr_bind_ret : forall (A B : Type) (a : A) (k : A -> M St B), mbind (mret a) k = k a.
Proof. intros A B a k. reflexivity. Qed.

(** The two epilogues (0xa1d8c after gz_read, 0xa1da0 after li a0,0): ra and s0 back, the frame popped, the return,
    at runtime state [Σ'] from memory [m2], whose frame cells are the entry's. *)
Lemma fr_exit : forall (f : option G) (file Bf n v : Z) (r : option G * Z * list Z) (Σ' : rts RT) (pc : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (j : list byte)
    (r0 t0 t1 t2 x0 x1 x2 x3 x4 x5 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pc = 0x8b0d0 ->
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst (fst r))) (wz (bv_unsigned sp + -64)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst (fst r))) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst (fst r))))%nat ->
  frame c s s2' m m2 sp ((Bf, Bf + n) :: ERRNO_IV) ->
  rw_cells bsegs m2 (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -64) ->
  fr_R f file Bf n r s2' m2 (wz v) ->
  frm0 fc -> lo + 64 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (fr_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file Bf n r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 x0 x1 (wz v) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m2 (seg_rom bsegs)).
Proof using Hlv_r lv_of Hfk_r fk_of Hlaws client.
  intros f file Bf n v r Σ' pc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo j r0 t0 t1 t2 x0 x1 x2 x3 x4 x5
         a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hpcs Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk HR Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 64) with 64 in Hsfr. replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  subst pc.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  all: unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  all: apply evt_done; split.
  all: try (unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
            split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs16; lia| rewrite Hs16; exact Ksfr]
                           | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|];
            split; [exact Hfr|]; split; [apply keeps_nil| exact KR]).
  all: split; [exact KART|]; split; [exact Hmi|].
  all: apply (stk_merge bsegs m2 lo (bv_unsigned sp + -64) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL, a handle not reading, a fatal error, or nothing to read: 0, through the epilogue. *)
Lemma gzfread_wexit : forall (f : option G) (file Bf size nitems : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  atf f file s m a3 -> rd_buf c s m sp Bf (size * nitems) -> rd_ok f s ->
  0 <= size < 2 ^ 31 -> 0 <= nitems < 2 ^ 31 -> size * nitems < 2 ^ 31 ->
  lo <= bv_unsigned sp - stack_of FGzfread -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g -> not_reading g = true \/ size * nitems = 0) ->
  evt bsegs (fr_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file Bf (size * nitems) (f, 0, []) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) (wz size) (wz nitems) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x8af70 m).
Proof using Hlv_r lv_of Hfk_r fk_of AF Hzri Hzrd CLAWS Hlaws Halign Hstk_rt law_errno_cellA.
  intros f file Bf size nitems ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha3] Hbuf Hrok Hsz Hni Hsn Hlo Hfc HART Hcall Hapi Hnr.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof CLAWS as (_ & _ & Lcstk).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hsn0 : 0 <= size * nitems) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  pose proof Hbuf as (HBf0 & HBf63 & Hclb & bs & Hbl & Hbs).
  pose proof (Lcstk c s m _ sp tp lo Bf (size * nitems) Henv Hclb) as HBfs.
  subst a3. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hbs) as Kbs. clear Hbs.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 64%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 64 junk [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mf end.
  unfold keep in Kf, Kenv, KART, Kbs.
  assert (HART0 : ART RT Σ mf).
  { apply (af_frame RT AF Σ m mf (bv_unsigned sp + -64) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m mf).
  { apply (disj_all_keeps bsegs _ _ m mf MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned f)) m mf).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m mf (owned f) sp (wz (bv_unsigned sp + -64)) tp lo Kenv ltac:(rewrite Esp; lia) MUo WM
                ltac:(assumption)) as Henv1.
  destruct (Lown c s m mf (owned f) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  pose proof (Lmono c s s m mf sp sp [] ((Bf, Bf + size * nitems) :: ERRNO_IV) Hfr0 ltac:(lia) (fun x _ => I)) as Hfr0'.
  (* 1.4: errno's cell at mf (law_errno_cellA at the pushed env) *)
  pose proof (fr_eca _ _ _ _ _ _ _ Henv1 Htp) as Hec0.
  assert (Hstk0 : stk bsegs mf lo (bv_unsigned sp + -64)) by exact Hst.
  assert (Harr0 : rd_arr mf Bf (size * nitems)).
  { exists bs. split; [exact Hbl|]. eapply u8arr_transport; [exact Kbs| exact MU| exact WM|]. rewrite Hbl.
    cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Hnil0 : bytes_at bsegs mf Bf (gz_bytes [])) by (unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia).
  pose proof (af_client_consts RT AF Σ mf HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. if_lit. zstep.
    eapply (fr_exit None 0 Bf (size * nitems) 0 (None, 0, []) Σ 0x8b0d0).
    - reflexivity.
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
    - unfold fr_R, res_api, res_file. cbn [fst snd].
      split; [split; [split; [rewrite gzw_wz; reflexivity| exact I]| split; [lia| split; [apply gz_step_same; lia|
                                                                                         intros g E; discriminate E]]]|].
      split; [intros g E; discriminate E| split; [exact Hnil0| split; [exact Harr0| split; [apply pot_keep_refl| exact Hec0]]]].
    - exact Hfc.
    - lia.
    - unfold USTACK_TOP in Htop; lia. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m mf file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ mf _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ mf _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc mf (addr (g_self g) + 24). rd Hacc mf (addr (g_self g) + 120). rd Hacc mf (addr (g_self g) + 76).
  rd Hacc mf (addr (g_self g)).
  hb (addr (g_self g) + 24). hb (addr (g_self g) + 120). hb (addr (g_self g) + 76). hb (addr (g_self g)).
  specialize (Hnr g eq_refl).
  assert (HRg : fr_R (Some g) (addr (g_self g)) Bf (size * nitems) (Some g, 0, []) s mf (wz 0)).
  { unfold fr_R, res_api, res_file. cbn [fst snd].
    split; [split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]| split; [lia| split; [apply gz_step_same; lia|
                                                                                          exact Hapi]]]|].
    split; [exact Hrok| split; [exact Hnil0| split; [exact Harr0| split; [apply pot_keep_refl| exact Hec0]]]]. }
  (* beqz a3: a handle *)
  zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo ltac:(first [exact Kenv | exact (proj1 Kenv)])) as Fal;
    cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  (* the shadow base; the check on mode passes; the mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  - (* not reading: 0 *)
    zstep.
    eapply (fr_exit (Some g) (addr (g_self g)) Bf (size * nitems) 0 (Some g, 0, []) Σ 0x8b0d0).
    all: first [reflexivity | exact Kenv | exact Henv1 | exact Hfr0' | exact FR | exact HART0 | exact Hstk0
               | exact HRg | assumption | lia | (unfold USTACK_TOP in Htop; lia)].
  - apply mod64_int_eq_l in K2; [|lia|lia].
    assert (Hag0 : g_again g = 0)
      by (destruct (Hapi g eq_refl) as (_ & _ & Her); pose proof (Her K2) as HH;
          repeat (match goal with H : _ /\ _ |- _ => destruct H end); lia).
    assert (Hnr2 : size * nitems = 0 \/ (g_err g <> 0 /\ g_err g <> -5 /\ x_have (g_x g) = 0)).
    { destruct Hnr as [Hn|Hn]; [| left; exact Hn]. right.
      destruct (fr_blk g Hn) as [Hn'|Hn']; [exfalso; apply Hn'; exact K2| exact Hn']. }
    assert (Eag : firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (wz 0)).
    { rewrite <- Hag0. exact (fr_pad0_again g pad0 L16). }
    rewrite Eag in Hhead.
    (* add s0; srl s1; add s1; lb; bnez: the shadow of err *)
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
    zstep. rewrite sx32_wz by lia.
    zstep. zstep. zstep. brf K4.
    2: (zstep; brf K5).
    (* a fatal error: again = 0 and x.have, through the shadow bytes *)
    3: { zstep. zstep. zstep. zstep. first [if_lit | br K51].
         zstep. zstep. first [if_lit | br K52].
         zstep. zstep. zstep. zstep. first [if_lit | br K53].
         zstep. rewrite sx32_wz by lia.
         zstep. brf K6.
         - zstep.
           eapply (fr_exit (Some g) (addr (g_self g)) Bf (size * nitems) 0 (Some g, 0, []) Σ 0x8b0d0).
           all: first [reflexivity | exact Kenv | exact Henv1 | exact Hfr0' | exact FR | exact HART0 | exact Hstk0
                      | exact HRg | assumption | lia | (unfold USTACK_TOP in Htop; lia)]. 
         - assert (Hz0 : size * nitems = 0).
           { destruct Hnr2 as [h|(h1 & h2 & h3)]; [exact h| exfalso].
             first [ (apply mod64_int_eq_l in K6; [|lia|lia]; lia) | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ]. }
           (* a31e4: the shadow of again, again = 0 *)
           zstep. zstep. zstep. zstep. first [if_lit | br K7].
           zstep. zstep. first [if_lit | br K8].
           (* B twin: B 0x8b0ac `mulhu a4,a1,a2; beqz a4` (no size = 0 test, no snez), then 0x8b0e4 *)
           zstep. rewrite (fr_mulhu0b size nitems) by lia. zstep. first [if_lit | br K11].
           zstep. zstep. brf K12; try (exfalso; lia).
           zstep.
           eapply (fr_exit (Some g) (addr (g_self g)) Bf (size * nitems) 0 (Some g, 0, []) Σ 0x8b0d0).
           all: first [reflexivity | exact Kenv | exact Henv1 | exact Hfr0' | exact FR | exact HART0 | exact Hstk0
                      | exact HRg | assumption | lia | (unfold USTACK_TOP in Htop; lia)]. }
    (* err is Z_OK or Z_BUF_ERROR: nothing to read *)
    all: assert (Hz0 : size * nitems = 0)
           by (destruct Hnr2 as [h|(h1 & h2 & h3)]; [exact h| exfalso];
               first [ (apply mod64_int_eq_l in K4; [|lia|lia]; lia)
                     | (apply mod64_int_eq_l in K5; [|lia|lia]; lia)
                     | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ]).
    all: (zstep; zstep; zstep; zstep; first [if_lit | br K7]).
    all: (zstep; zstep; first [if_lit | br K8]).
    (* B twin: B 0x8b0ac `mulhu; beqz` (no size = 0 test, no snez), then 0x8b0e4 *)
    all: (zstep; rewrite (fr_mulhu0b size nitems) by lia; zstep; first [if_lit | br K11];
          zstep; zstep; brf K12; try (exfalso; lia)).
    all: zstep.
    all: eapply (fr_exit (Some g) (addr (g_self g)) Bf (size * nitems) 0 (Some g, 0, []) Σ 0x8b0d0).
    all: first [reflexivity | exact Kenv | exact Henv1 | exact Hfr0' | exact FR | exact HART0 | exact Hstk0
               | exact HRg | assumption | lia | (unfold USTACK_TOP in Htop; lia)].
Qed.

(** At gz_read's entry (ASan 0xa1674, the call at 0xa1d84 returning to 0xa1d88): the machine state, and what the rest
    of the walk needs of memory [m1]. *)
Definition fr_w1 (g : G) (s : St) (m : mem) (c : Cl) (lo Bf size nitems : Z) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (j : list byte) (s1x a3 a4 a5 a6 a7x t0x : word),
    ms = entry_st (wz 0x8b0c0) (wz (bv_unsigned sp + -64)) gp tp t0x t1 t2 (wz size) s1x
           (wz (addr (g_self g))) (wz Bf) (wz (size * nitems)) a3 a4 a5 a6 a7x
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x8aa18 m1
    /\ env c s m1 (owned (Some g)) (wz (bv_unsigned sp + -64)) tp lo
    /\ frame c s s m m1 sp [] /\ munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono bsegs m m1
    /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -64)
    /\ rw_cells bsegs m1 (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ gzf s m1 (addr (g_self g)) (Some g).

(** From gzfread's entry to gz_read's, for a reading handle without a fatal error and something to read. *)
Lemma gzfread_w1 : forall (g : G) (Bf size nitems : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  atf (Some g) (addr (g_self g)) s m a3 ->
  0 <= size < 2 ^ 31 -> 0 <= nitems < 2 ^ 31 -> size * nitems < 2 ^ 31 -> size * nitems <> 0 ->
  lo <= bv_unsigned sp - stack_of FGzfread -> ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok (Some g) ->
  g_mode g = GZ_READ -> (g_err g = 0 \/ g_err g = -5 \/ x_have (g_x g) <> 0) ->
  evt bsegs (fr_w1 g s m c lo Bf size nitems Σ ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
               t6 F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) (wz size) (wz nitems) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x8af70 m).
Proof using Hlv_r lv_of Hfk_r fk_of AF Hzri Hzrd Hlaws Halign client Hstk_rt.
  intros g Bf size nitems ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha3] Hsz Hni Hsn Hn0 Hlo HART Hcall Hapi Hm Herr.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hsn0 : 0 <= size * nitems) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hs0 : size <> 0) by (intros E; apply Hn0; rewrite E; lia).
  assert (Hi0 : nitems <> 0) by (intros E; apply Hn0; rewrite E; lia).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  subst a3. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv.
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo ltac:(first [exact Kenv | exact (proj1 Kenv)])) as Fal;
    cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 64%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 64 junk [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mf end.
  unfold keep in Kf, Kenv, KART.
  assert (HART0 : ART RT Σ mf).
  { apply (af_frame RT AF Σ m mf (bv_unsigned sp + -64) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m mf).
  { apply (disj_all_keeps bsegs _ _ m mf MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m mf).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m mf (owned (Some g)) sp (wz (bv_unsigned sp + -64)) tp lo Kenv ltac:(rewrite Esp; lia) MUo
                WM ltac:(assumption)) as Henv1.
  destruct (Lown c s m mf (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  assert (Hstk0 : stk bsegs mf lo (bv_unsigned sp + -64)) by exact Hst.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m mf _ g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[_ Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ mf _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ mf _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (af_client_consts RT AF Σ mf HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  rd Hacc mf (addr (g_self g) + 24). rd Hacc mf (addr (g_self g) + 120). rd Hacc mf (addr (g_self g) + 76).
  rd Hacc mf (addr (g_self g)).
  hb (addr (g_self g) + 24). hb (addr (g_self g) + 120). hb (addr (g_self g) + 76). hb (addr (g_self g)).
  unfold GZ_READ in Hm.
  assert (Hag0 : g_again g = 0)
    by (destruct (Hapi g eq_refl) as (_ & _ & Her); pose proof (Her Hm) as HH;
        repeat (match goal with H : _ /\ _ |- _ => destruct H end); lia).
  assert (Eag : firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (wz 0)).
  { rewrite <- Hag0. exact (fr_pad0_again g pad0 L16). }
  rewrite Eag in Hhead.
  assert (Hcases : g_err g = 0 \/ g_err g = -5 \/ (g_err g <> 0 /\ g_err g <> -5 /\ x_have (g_x g) <> 0)).
  { destruct (Z.eq_dec (g_err g) 0) as [E0|N0]; [left; exact E0|].
    destruct (Z.eq_dec (g_err g) (-5)) as [E5|N5]; [right; left; exact E5|]. right; right.
    split; [exact N0| split; [exact N5|]]. destruct Herr as [E|[E|E]]; [exfalso; lia| exfalso; lia| exact E]. }
  destruct Hcases as [Ee|[Ee|(Ee0 & Ee5 & Eh)]]; [rewrite Ee in Hhead| rewrite Ee in Hhead|].
  (* beqz a3: a handle *)
  all: zstep. all: br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  all: zstep. all: zstep. all: brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  (* the shadow base; the check on mode passes; the mode is GZ_READ *)
  all: (zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; first [if_lit | br K1]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: (zstep; zstep; zstep; br K2).
  (* the check on err passes; err is 0, or Z_BUF_ERROR *)
  all: (zstep; zstep; zstep; zstep; zstep; first [if_lit | br K3]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: (zstep; zstep; zstep). 1,2: first [if_lit | br K4].
  3: (brf K4; [exfalso; first [ (apply mod64_int_eq_l in K4; [|lia|lia]; lia)
                              | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ] | idtac]).
  1: (zstep; first [if_lit | br K5]).
  3: (zstep; brf K5; [exfalso; first [ (apply mod64_int_eq_l in K5; [|lia|lia]; lia)
                              | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ] | idtac]).
  3: (zstep; zstep; zstep; zstep; first [if_lit | br K51]; zstep; zstep; first [if_lit | br K52];
      zstep; zstep; zstep; zstep; first [if_lit | br K53]; zstep; rewrite sx32_wz by lia; zstep; brf K54;
      [exfalso; first [ (apply mod64_int_eq_l in K54; [|lia|lia]; lia)
                      | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ] | idtac]).
  (* a31e4: the shadow of again, again = 0 *)
  all: (zstep; zstep; zstep; zstep; first [if_lit | br K6]).
  all: (zstep; zstep; first [if_lit | br K7]).
  (* size <> 0; mulhu finds no overflow; size * nitems <> 0 *)
  (* B twin: B 0x8b0ac `mulhu a4,a1,a2; beqz a4` (no size test, no snez) *)
  all: zstep. all: rewrite (fr_mulhu0b size nitems) by lia. all: zstep. all: first [if_lit | br K9].
  all: zstep. all: zstep. all: br K10.
  (* gz_read(state, buf, size * nitems) *)
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  all: apply evt_done; do 9 eexists; split; [reflexivity|].
  all: split; [exact Henv1|]. all: split; [exact Hfr0|]. all: split; [exact MU|]. all: split; [exact WM|].
  all: split; [assumption|]. all: split; [exact HART0|]. all: split; [exact Hstk0|]. all: split; [exact FR| exact Hf0].
Qed.

(** From gz_read's return (0xa1d88) to gzfread's: divu, the count of whole items, through the epilogue.  The facts
    are gz_read's post, taken apart. *)
Lemma gzfread_w2 : forall (g g1 : G) (got : list Z) (Σ' : rts RT) (s1x : word) (j : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s' : St) (m m1 m2 : mem)
    (lo Bf size nitems : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  env c s' m2 (owned (Some g1)) (wz (bv_unsigned sp + -64)) tp lo ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (Some g1)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (Some g1)))%nat ->
  frame c s s m m1 sp ((Bf, Bf + size * nitems) :: ERRNO_IV) ->
  frame c s s' m1 m2 (wz (bv_unsigned sp + -64)) ((Bf, Bf + size * nitems) :: ERRNO_IV) ->
  rw_cells bsegs m1 (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (Bf + size * nitems <= lo \/ bv_unsigned sp <= Bf) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -64) ->
  gzf s' m2 (addr (g_self g)) (Some g1) -> gz_er (Some g1) -> rd_ok (Some g1) s' ->
  bytes_at bsegs m2 Bf (gz_bytes got) -> g_mode g1 = GZ_READ -> gz_used g1 <= gz_used g + size * nitems ->
  zlen got <= size * nitems -> rd_arr m2 Bf (size * nitems) -> g_fd g1 = g_fd g -> x_pos (g_x g) <= x_pos (g_x g1) ->
  g_mode g = GZ_READ -> 0 < size < 2 ^ 31 -> 0 <= nitems < 2 ^ 31 -> size * nitems < 2 ^ 31 ->
  frm0 fc -> lo + 64 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (fr_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g)) Bf
               (size * nitems) (Some g1, zlen got / size, got) s')
    (MS (mkR (wz 0x8b0c0) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz size) s1x (wz (zlen got)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x8b0c0)) fc None m2 (seg_rom bsegs)).
Proof using Hlv_r lv_of Hfk_r fk_of Hlaws client law_errno_cellA.
  intros g g1 got Σ' s1x j ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 m2 lo Bf size nitems t0 t1 t2 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Henv0 Htp Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr1 Hfr2 FR HBfs HART2 Hmi2 Hstk2 Hgf2
         Her1 Hrok1 Hb2 Hm1 Hused Hgl Hall Hfd1 Hp1 Hm Hsz Hni Hsn Hfc Hlo Hsp63.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  (* 1.4: errno's cell below lo, and at m2 (law_errno_cellA) *)
  pose proof (fr_elo _ _ _ _ _ _ _ Henv0 Htp) as ELO.
  pose proof (fr_eca _ _ _ _ _ _ _ Henv2 Htp) as Hec2.
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  replace (ret_pc (wz 569536)) with (wz 569536) by (apply bv_eq; vm_compute; reflexivity).
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    change (Z.of_nat 16) with 16 in Hx.
    eapply Labove; [exact Hfr2| rewrite Hs16; lia|]. unfold ERRNO_IV. cbn [outside].
    split; [lia| split; [lia| exact I]]. }
  assert (Hfr12 : frame c s s' m m2 sp ((Bf, Bf + size * nitems) :: ERRNO_IV)).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ _ _ Hfr2 ltac:(rewrite Hs16; lia) (fun x H => H))). }
  clear FR Hfr1 Hfr2.
  assert (Hz0 : 0 <= zlen got) by (unfold zlen; lia).
  assert (Hq0 : 0 <= zlen got / size) by (apply Z.div_pos; lia).
  assert (Hq1 : zlen got / size <= zlen got) by (apply Z.div_le_upper_bound; nia).
  (* B twin: B 0x8b100 `beqz s0` (UBSan: the divisor size is 0), not taken: 0 < size *)
  zstep. br KD.
  (* divu a0,a0,s0 *)
  zstep. rewrite fr_divu by lia. zstep.
  eapply (fr_exit (Some g) (addr (g_self g)) Bf (size * nitems) (zlen got / size) (Some g1, zlen got / size, got) Σ'
            0x8b0d0).
  - reflexivity.
  - exact Henv0.
  - exact Henv2.
  - exact Htp.
  - exact Hlive2.
  - exact Hcl2.
  - exact Hcf2.
  - exact Hbd2.
  - exact Hfr12.
  - exact FR2.
  - exact HART2.
  - exact Hmi2.
  - exact Hstk2.
  - unfold fr_R, res_api, res_file. cbn [fst snd]. split.
    + split; [split; [rewrite gzw_wz; reflexivity| exact Hgf2]|].
      split; [lia|].
      split; [|exact (pf_api_read g1 Her1 Hm1)].
      split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1|]].
      split; [eapply Z.le_trans; [exact Hused| apply Z.add_le_mono_r, Z.le_max_r]| lia].
    + split; [exact Hrok1|]. split; [exact Hb2| split; [exact Hall|]]. split; [| exact Hec2].
      intros ga gb E1 E2. cbn [fst] in E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Hm1; exact (eq_sym Hm)|].
      intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
  - exact Hfc.
  - lia.
  - exact Hsp63.
Qed.

Theorem gzfread_okA : gzfread_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                        frame client cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof using READC Hlv_r Hcr_r Hfk_r Hcr0 Hnobs AF Hzri Hzrd CLSP CLAWS Hlaws Halign Hstk_rt Hstk_r Hpcr Hpc gbind_mbind gret_mret law_errno_cellA.
  unfold gzfread_stmtA, gz_contract_A, call_contract_A. intros f file Bf size nitems Hsz Hni Hsn Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (Ha0 & Ha1 & Ha2 & Hat & Hbuf & Hrok & Hhome & _). subst a0 a1 a2.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hsn0 : 0 <= size * nitems) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  unfold gzfread. cbv beta iota zeta.
  assert (Hexit : (forall g, f = Some g -> not_reading g = true \/ size * nitems = 0) ->
                  implMA bsegs node nstep obsF (gret gops (f, 0, [])) s
                    (fun r s' cf' => exists Σ' : rts RT,
                       ASTA RT Σ' (fun _ => True)
                         (fr_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file Bf (size * nitems) r
                            s') cf'
                       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGzfread <= rt_credit RT Σ'
                       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzfread)%nat
                       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned (fst (fst r)))) cf).
  { intros Hn. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (fr_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file Bf (size * nitems) (f, 0, []) s)
             cf Hms HAp).
    - intros ms <-. exact (gzfread_wexit f file Bf size nitems ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                             s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hbuf Hrok Hsz Hni Hsn Hlo Hfc HART
                             Hcall Hapi Hn).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]]]]. }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  destruct (not_reading g) eqn:Enr; [apply Hexit; intros g' E; inversion E; subst g'; left; exact Enr|].
  destruct (pi_reading g Enr) as [Hm Herr00].
  assert (Hag0 : g_again g = 0)
    by (destruct (Hapi g eq_refl) as (_ & _ & Her); pose proof (Her Hm) as HH;
        repeat (match goal with H : _ /\ _ |- _ => destruct H end); lia).
  assert (Hru : read_unstall gops g = gret gops g) by (unfold read_unstall; rewrite Hag0; reflexivity).
  assert (Herr0 : g_err g = 0 \/ g_err g = -5 \/ x_have (g_x g) <> 0)
    by (destruct (pi_unblocked g Herr00) as [H|[H|H]]; [destruct H as [H|H]; [left; exact H| right; left; exact H]
                                                      | exfalso; lia| right; right; exact H]).
  rewrite Hru, gret_mret, gbind_mbind, fr_bind_ret. cbv beta.
  replace ((nitems * size) mod 2 ^ 64) with (size * nitems) by (rewrite Z.mul_comm; symmetry; apply Z.mod_small; lia).
  replace (negb (size =? 0) && negb ((size * nitems) / size =? nitems)) with false.
  2: { destruct (Z.eq_dec size 0) as [E|E]; [subst size; reflexivity|].
       rewrite (Z.mul_comm size nitems), Z.div_mul by exact E. rewrite Z.eqb_refl. cbn [negb andb].
       rewrite andb_false_r. reflexivity. }
  cbv iota.
  destruct (Z.eq_dec (size * nitems) 0) as [E0|E0].
  { replace (size * nitems =? 0) with true by (symmetry; apply Z.eqb_eq; exact E0). cbv iota.
    apply Hexit. intros g' E; inversion E; subst g'; right; exact E0. }
  replace (size * nitems =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0). cbv iota.
  assert (Es : 0 < size) by (destruct (Z.eq_dec size 0) as [E|E]; [rewrite E in E0; lia| lia]).
  rewrite gbind_mbind.
  destruct Hat as [Hf Ha3]. pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file.
  pose proof Hbuf as (HBf0 & HBf63 & Hclb & bs & Hbl & Hbs).
  pose proof CLAWS as (_ & _ & Lcstk).
  pose proof (Lcstk c s m _ sp tp lo Bf (size * nitems) Henv0 Hclb) as HBfs.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (fr_w1 g s m c lo Bf size nitems Σ ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc) cf Hms HAp).
  - intros ms <-. exact (gzfread_w1 g Bf size nitems ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                           s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv (conj Hf Ha3) Hsz Hni Hsn E0 Hlo HART Hcall Hapi Hm
                           Herr0).
  - intros ms' c' (m1 & j1 & s1x & a3' & a4' & a5' & a6' & a7x & t0x & -> & Henv1 & Hfr1 & MU1 & WM1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1) HA1.
    rewrite <- Hpcr in HA1.
    pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                         & Lcsep & Lcw).
    pose proof (Lmono c s s m m1 sp sp [] ((Bf, Bf + size * nitems) :: ERRNO_IV) Hfr1 ltac:(lia) (fun x _ => I)) as Hfr1'.
    assert (Hbuf1 : rd_buf c s m1 (wz (bv_unsigned sp + -64)) Bf (size * nitems)).
    { split; [exact HBf0|]. split; [exact HBf63|].
      split; [apply (CLSP c s sp _ Bf (size * nitems) Hclb); rewrite Esp; lia|].
      exists bs. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. rewrite Hbl.
      cbn [disjoint_from]. split; [lia| exact I]. }
    (* where it lives, at gz_read's sp: a client chunk, or the stack above gzfread's sp, so above gz_read's *)
    assert (Hhome1 : buf_homeA cl_live c (wz (bv_unsigned sp + -64)) Bf (size * nitems)).
    { intros Hn. destruct (Hhome Hn) as [Hl|Hs]; [left; exact Hl| right; rewrite Esp; lia]. }
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    + exact (READC g (addr (g_self g)) Bf (size * nitems) ltac:(lia) Hroom).
    + split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    + cbv beta. split; [split; [split; [exact Hf1| reflexivity]| split; [exact Hm| split; [exact (api_er (Some g) Hapi)
                                                                                     | exact Hrok]]]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Hbuf1| split; [exact Hhome1| exact (fr_eca _ _ _ _ _ _ _ Henv1 Htp)]].
    + exact (bs_push RT AF Σ m m1 (bv_unsigned sp + -64) (bv_unsigned sp) [(Bf, size * nitems)] HART MU1 ltac:(lia)
               HBs).
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART1.
    + split; [rewrite Esp; exact Hstk1|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK; lia|].
      split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp. lia.
    + lia.
    + lia.
    + lia.
    + exact HA1.
    + intros [g1 got] s' cf' (Σ' & HA2 & Hfrs' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
      cbv beta iota zeta. rewrite gret_mret.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
               (fr_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g)) Bf
                  (size * nitems) (Some g1, zlen got / size, got) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
      * intros ms2 [Hpost Haft].
        destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                           -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & _ & HR2).
        destruct HR2 as (Eb0 & (Hgf2 & Her1 & Hrok1) & Hb2 & Hm1 & Hused & Hgl & Hall & Hfd1 & Hp1 & _).
        cbn [fst snd] in *. subst b0.
        destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp in Hstk2.
        change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
        change (stk bsegs m2 lo (bv_unsigned sp + -64)) in Hstk2.
        exact (gzfread_w2 g g1 got Σ' s1x j1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 m2 lo Bf size nitems
                 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 Henv0 Htp Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr1' Hfr2 FR1 HBfs
                 HART2 Hmi2 Hstk2 Hgf2 Her1 Hrok1 Hb2 Hm1 Hused Hgl Hall Hfd1 Hp1 Hm ltac:(lia) Hni Hsn Hfc2 ltac:(lia)
                 Hsp63).
      * intros c'' H. destruct (asta_unpin RT Σ' (fun _ => True) _ _ c'' H) as [HA' _].
        exists Σ'. split; [exact HA'| split; [exact Hfrs'| split; [lia| split; [exact Hsp0'| split; [exact Hvs'| split; [lia| exact Hlk']]]]]].
Qed.

End Gzfread.
