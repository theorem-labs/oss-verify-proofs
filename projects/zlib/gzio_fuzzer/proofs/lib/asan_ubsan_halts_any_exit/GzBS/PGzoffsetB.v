(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(* B twin: the UBSan alignment arms' low bits. *)
Lemma land7_mod_b : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Notation wz := (Z_to_bv 64).

Lemma of_zx32A : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Section Gzoffset.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Hypothesis Hpc : pc_of FGzoffset = 0x89078.
Hypothesis Hcpc : cpc_of CLseek = 0xc7214.
Hypothesis Hstk_l : 48 + cstack_of CLseek <= stack_of FGzoffset.
Hypothesis Hstk_rt : 48 + RT_STACK <= stack_of FGzoffset.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
(* B twin: the both image's UBSan arm checks the handle's alignment; every owned block is 16-aligned
. *)
Hypothesis Halign : law_owned_align addr env.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hcr0 : 0 <= cr_of FGzoffset.
Hypothesis Hlseek : lseek_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_same := (GzContracts.res_same bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzoffset's post at runtime state [Σ'] (the call's [gz_post] and [rt_after]). *)
Definition of_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file : Z) (r : Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
               ERRNO_IV [] (fun _ : Z => owned f)
               (fun r s' m' a0' => res_same f file r s' m' a0' /\ errno_cellA m') r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogue at 0x88a68 (ra, s0..s3 back, the frame popped, the return), at runtime state [Σ'] from memory
    [m2], whose frame cells are the entry's. *)
Lemma of_exit : forall (f : option G) (file r : Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 x2 x3 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : list byte),
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned f) (wz (bv_unsigned sp + -48)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned f) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned f))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -48) ->
  res_same f file r s2' m2 a0 -> errno_cellA m2 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (of_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x89154) fc None m2 (seg_rom bsegs)).
Proof using Hlaws client.
  intros f file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 x2 x3 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc junk Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk HR Hec Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 48) with 48 in Hsfr. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ (conj HR Hec)) as KR. clear HR Hec.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs48; lia| rewrite Hs48; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -48) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL, or a handle neither reading nor writing: -1, through the epilogue. *)
Lemma gzoffset_wexit : forall (f : option G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 -> errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzoffset -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g -> not_rw g = true) ->
  evt bsegs (of_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (-1) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x89078 m).
Proof using AF Hzri Hzrd Hlaws client Halign Hstk_rt.
  intros f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hec Hlo Hsp Hfc HART Hcall Hapi Hnrw.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Kf, Kenv, KART, Kec.
  assert (Hec0 : errno_cellA m0).
  { apply (errno_munch m m0 _ Kec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I]. }
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -48) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned f)) m m0).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m0 (owned f) sp (wz (bv_unsigned sp + -48)) tp lo Kenv ltac:(rewrite Esp; lia) MUo WM
                ltac:(assumption)) as Henv1.
  destruct (Lown c s m m0 (owned f) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0r].
  pose proof (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr0r (Z.le_refl _) (fun _ _ => I)) as Hfr0. clear Hfr0r.
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. zstep. if_lit.
    eapply (of_exit None 0 (-1) Σ). all: first [eassumption | lia | (unfold USTACK_TOP in Htop; lia) | idtac].
    split; [rewrite gzw_wz; reflexivity| split; [lia| split; [reflexivity| intros g E; discriminate E]]]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m0 _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  specialize (Hnrw g eq_refl).
  zstep. zstep. zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; clear - KA Hal; lia).
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  1: { exfalso. apply mod64_int_eq_l in K2; [|lia|lia]. unfold not_rw in Hnrw. rewrite K2 in Hnrw.
       rewrite orb_true_r in Hnrw. discriminate. }
  zstep. zstep. zstep. brf K3.
  2: { exfalso. apply mod64_int_eq_l in K3; [|lia|lia]. unfold not_rw in Hnrw. rewrite K3 in Hnrw.
       discriminate. }
  eapply (of_exit (Some g) (addr (g_self g)) (-1) Σ). all: first [eassumption | lia | (unfold USTACK_TOP in Htop; lia) | idtac].
  split; [rewrite gzw_wz; reflexivity| split; [lia| exact Hf0]].
Qed.

(** At lseek's entry: the machine state, and what the rest of the walk needs of memory [m1]. *)
Definition of_w1 (g : G) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte),
    ms = entry_st (wz 0x89104) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (addr (g_self g)))
           (wz (addr (g_self g) + 24)) (wz (g_fd g)) (wz 0) (wz 1) a3 a4 a5 a6 a7 (wz 2147450880)
           (wz ((addr (g_self g) + 24) ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0xc7214 m1
    /\ env c s m1 (owned (Some g)) (wz (bv_unsigned sp + -48)) tp lo
    /\ frame c s s m m1 sp [] /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ ART RT Σ m1
    /\ stk bsegs m1 lo (bv_unsigned sp + -48)
    /\ rw_cells bsegs m1 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ gzf s m1 (addr (g_self g)) (Some g) /\ errno_cellA m1.

(** From gzoffset's entry to lseek's, for a reading or writing handle. *)
Lemma gzoffset_w1 : forall (g : G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g) file s m a0 ->
  errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzoffset -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok (Some g) -> not_rw g = false ->
  evt bsegs (of_w1 g s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
               t6 F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x89078 m).
Proof using AF Hzri Hzrd Hlaws client Halign Hstk_rt.
  intros g file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hec Hlo Hsp Hfc HART Hcall Hapi Hrw.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Kf, Kenv, KART, Kec.
  assert (Hec0 : errno_cellA m0).
  { apply (errno_munch m m0 _ Kec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I]. }
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -48) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m0).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m0 (owned (Some g)) sp (wz (bv_unsigned sp + -48)) tp lo Kenv ltac:(rewrite Esp; lia) MUo
                WM ltac:(assumption)) as Henv1.
  destruct (Lown c s m m0 (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m0 _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 28) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 28) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 28) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  (* mv s0,a0; li a0,-1; beqz s0 *)
  zstep. zstep. zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA1; try (exfalso; rewrite land7_mod_b in KA1; clear - KA1 Hal; lia).
  (* the shadow base, then the check on mode passes *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  2: (zstep; zstep; zstep; brf K3).
  2: { exfalso. unfold not_rw in Hrw. apply negb_false_iff in Hrw. apply orb_true_iff in Hrw.
       destruct Hrw as [E|E]; apply Z.eqb_eq in E; unfold GZ_READ, GZ_WRITE in E; rewrite E in *;
       [apply K3| apply K2]; reflexivity. }
  (* the check on fd passes; lseek(fd, 0, SEEK_CUR) *)
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: first [if_lit | br K4].
  all: zstep. all: rewrite sx32_wz by lia.
  all: zstep. all: zstep. all: zstep.
  all: apply evt_done; do 2 eexists; split; [reflexivity|].
  all: split; [exact Henv1|]. all: split; [exact Hfr0|]. all: split; [exact WM|]. all: split; [assumption|].
  all: split; [exact HART0|]. all: split; [exact Hstk0|]. all: split; [exact FR| split; [exact Hf0| exact Hec0]].
Qed.

(** lseek's post, as its [call_contract_A] gives it back at gzoffset's call. *)
Definition of_lpost (g : G) (s : St) (m1 : mem) (c : Cl) (lo : Z) (Σ' : rts RT) (r : Z + Z) (s' : St)
    (sp gp tp s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x89104) (wz (bv_unsigned sp + -48)) gp tp
               (wz (addr (g_self g))) (wz (addr (g_self g) + 24)) (wz 2147450880)
               (wz ((addr (g_self g) + 24) ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11 c s m1 lo
               ERRNO_IV (fp_of addr (owned (Some g))) (fun _ => owned (Some g))
               (fun r _ m' a0' => match r with inl o => a0' = wz o /\ 0 <= o < 2 ^ 63 | inr _ => a0' = wz (-1) end
                                 /\ errno_cellA m')
               r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -48))) lo m1 (ms_mem ms').

Definition of_res (g : G) (r : Z + Z) : Z :=
  match r with inr _ => -1 | inl o => if g_mode g =? GZ_READ then o - s_ain (g_strm g) else o end.

(** From lseek's return to gzoffset's: -1 if it failed, else the offset (less avail_in when reading). *)
Lemma gzoffset_w2 : forall (g : G) (r : Z + Z) (Σ' : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (c : Cl) (s s' : St) (lo : Z) (junk : list byte) ms,
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  frame c s s m m1 sp [] -> wmono bsegs m m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  gzf s m1 (addr (g_self g)) (Some g) -> api_ok (Some g) -> not_rw g = false ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> 0x627000 <= lo ->
  of_lpost g s m1 c lo Σ' r s' sp gp tp s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  evt bsegs (of_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
               (of_res g r) s') ms.
Proof using AF Hzri Hzrd Hlaws client.
  intros g r Σ' ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m m1 c s
         s' lo junk ms Henv Htp Hfr1 WM1 FR Hf1 Hapi Hrw Hlo Hsp63 Hseg [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48).
  { apply unsigned_lit. pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _). lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & Hkp2 & [HR2 Hec2]).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs48 in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -48)) in Hstk2.
  replace (ret_pc (wz 561412)) with (wz 561412) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs48; lia|].
    unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. cbn [cells_size csize Nat.add Z.of_nat] in Hx. lia. }
  assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))
                  (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Hs48; lia) (fun x H => H))). }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s' m1 m2 _ g Hf1
                (proj1 (Hapi g eq_refl)) Hkp2) as Hf2.
  clear FR Hfr1 Hfr2 Hkp2 Hf1 WM1.
  pose proof Hf2 as Hf2'. destruct Hf2' as [[_ Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold zs_head, GZ_OFF_STRM in Hzs.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ')) by (inversion Hlive2; assumption).
  pose proof (af_acc_live RT AF Σ' m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ' m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m2 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m2 _ _ (addr (g_self g) + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (bytes_at_ov_read bsegs m2 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m2 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  unfold of_res.
  destruct r as [o|e]; cbv iota in HR2 |- *.
  2: { (* lseek failed: -1 *)
    subst b0. zstep. zstep. zstep. first [if_lit | br K].
    eapply (of_exit (Some g) (addr (g_self g)) (-1) Σ'). all: first [eassumption | lia | idtac].
    split; [rewrite gzw_wz; reflexivity| split; [lia| exact Hf2]]. }
  destruct HR2 as [-> Ho].
  zstep. zstep. zstep. br K.
  zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep. brf K2.
  - (* not reading (so writing): the offset *)
    replace (g_mode g =? GZ_READ) with false
      by (symmetry; apply Z.eqb_neq; intros E; apply K2; unfold GZ_READ in E; rewrite E; reflexivity).
    eapply (of_exit (Some g) (addr (g_self g)) o Σ'). all: first [eassumption | lia | idtac].
    split; [rewrite gzw_wz; reflexivity| split; [lia| exact Hf2]].
  - (* reading: less avail_in *)
    apply mod64_int_eq_l in K2; [|lia|lia].
    replace (g_mode g =? GZ_READ) with true by (symmetry; apply Z.eqb_eq; exact K2).
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
    zstep. rewrite (of_zx32A (s_ain (g_strm g))) by lia.
    (* B twin: B 0x89184..0x89190, the UBSan signed-overflow check of o - s_ain (sgtz; sub; slt; bne) *)
    zstep. zstep. zstep. zstep. ubr KO.
    eapply (of_exit (Some g) (addr (g_self g)) (o - s_ain (g_strm g)) Σ'). all: first [eassumption | lia | idtac].
    split; [rewrite gzw_wz; f_equal; rewrite ?unsigned_lit by lia; lia| split; [lia| exact Hf2]].
Qed.

Theorem gzoffset_okA : gzoffset_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                         frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof using Hlseek Hcr0 Hnobs AF Hzri Hzrd Hlaws client Halign Hstk_rt Hstk_l Hcpc Hpc cstack_of cpc_of gbind_mbind gret_mret.
  unfold gzoffset_stmtA, gz_contract_A, call_contract_A. intros f file Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv [Hat Hec] _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  (* the free stack lies above the image, so above errno's cell *)
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  unfold gzoffset, gzoffset64.
  assert (Hexit : (forall g, f = Some g -> not_rw g = true) ->
                  implMA bsegs node nstep obsF (gret gops (-1)) s
                    (fun r s' cf' => exists Σ' : rts RT,
                       ASTA RT Σ' (fun _ => True)
                         (of_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s') cf'
                       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGzoffset <= rt_credit RT Σ'
                       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzoffset)%nat
                       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned f)) cf).
  { intros Hn. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (of_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (-1) s) cf Hms HAp).
    - intros ms <-. exact (gzoffset_wexit f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                             s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hlo Hsp Hfc HART Hcall Hapi Hn).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity|
        split; [lia| exact (live_keep_refl _ _ _)]]]]]]. }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  destruct (not_rw g) eqn:Hrw; [apply Hexit; intros g' E; inversion E; subst g'; exact Hrw|].
  rewrite gbind_mbind.
  destruct Hat as [Hf Ha0]. pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (of_w1 g s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc) cf Hms HAp).
  - intros ms <-. exact (gzoffset_w1 g (addr (g_self g)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                           s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv (conj Hf Ha0) Hec Hlo Hsp Hfc HART Hcall
                           Hapi Hrw).
  - intros ms' c' (m1 & junk & -> & Henv1 & Hfr1 & WM1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1 & Hec1) HA1.
    pose proof (Hlseek (owned (Some g)) (g_fd g) 0 SEEK_CUR) as HL. rewrite Hcpc in HL.
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply HL; unfold in_int, SEEK_CUR; [destruct Hf as [_ Hok]; destruct (Hok g eq_refl) as [Hgok _];
                                           gz_ok_parts Hgok; lia| lia| lia].
    + split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    + split; [rewrite gzw_wz; reflexivity| split; [rewrite gzw_wz; reflexivity| split; [reflexivity| exact Hec1]]].
    + constructor.
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART1.
    + split; [rewrite Esp; exact Hstk1|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK; lia|].
      split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp. lia.
    + lia.
    + lia.
    + lia.
    + exact HA1.
    + intros r s' cf' (Σ' & HA2 & Hfr' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
      replace ((fun r0 : Z + Z => match r0 with inr _ => gret gops (-1)
                                  | inl o => gret gops (if g_mode g =? GZ_READ then o - s_ain (g_strm g) else o) end) r)
        with (gret gops (of_res g r)) by (destruct r; reflexivity).
      rewrite gret_mret.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
               (of_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                  (of_res g r) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
      * intros ms2 Hms2. exact (gzoffset_w2 g r Σ' ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                  s10 s11 t3 t4 t5 t6 F fc m m1 c s s' lo junk ms2 Henv0 Htp Hfr1 WM1 FR1 Hf1 Hapi Hrw
                                  ltac:(lia) Hsp63 Hseg Hms2).
      * intros c'' H. destruct (asta_unpin RT Σ' (fun _ => True) _ _ c'' H) as [HA' _].
        exists Σ'. split; [exact HA'| split; [exact Hfr'| split; [lia| split; [exact Hsp0'| split; [exact Hvs'| split; [lia| exact Hlk']]]]]].
Qed.

End Gzoffset.
