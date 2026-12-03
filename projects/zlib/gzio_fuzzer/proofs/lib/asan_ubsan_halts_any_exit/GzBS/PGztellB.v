(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB PGzeofB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require WalkB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(* B twin: the UBSan alignment arms' low bits. *)
Lemma land7_mod_b : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Section Gztell.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGztell = 0x88f70.
Hypothesis Hstk : 16 <= stack_of FGztell.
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
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hcr0 : 0 <= cr_of FGztell.

Local Notation owned := (GzContracts.owned dblocks iblocks).

(** GzP.GzLeaf's [gztell_rng] (generic in the image). *)
Lemma gztell_rngA : forall f : option G, (forall g, f = Some g -> gz_ok g) -> gz_room f 0 -> - 2 ^ 63 <= gztell f < 2 ^ 63.
Proof.
  intros [g|] Hok Hroom; unfold gztell, gztell64; [| lia].
  specialize (Hok g eq_refl). pose proof (gz_room_ok g 0 Hok Hroom) as R. gz_ok_parts Hok. unfold POS_MAX in *.
  destruct (not_rw g); [lia|]. destruct (negb (g_past g =? 0)); lia.
Qed.

(** The evt stretch: from gztell's entry to its return, on the restricted machine state. *)
Lemma gztell_walk : forall (f : option G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 ->
  lo <= bv_unsigned sp - stack_of FGztell -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> gz_room f 0 -> api_ok f ->
  evt bsegs (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ) frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          c s m lo [] [] (fun _ : Z => owned f)
                          (GzContracts.res_same bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file)
                          (gztell f) s ms'
                        /\ rt_after_f RT Σ (bv_unsigned sp) lo m (ms_mem ms'))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x88f70 m).
Proof.
  intros f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hlo Hsp Hfc HART Hcall Hroom Hapi.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 16%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 16 junk [] [8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep.
  unfold keep in Kf, Kenv, KART.
  (* the runtime, the owned blocks and the GOT cells after the frame push *)
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -16) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct (Lown c s m m0 (owned f) sp tp lo Kenv) as [Henv0 Hfr0].
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  { exact WM. }
  { exact Hmi. }
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp)).
  { pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
    change (Z.of_nat 16) with 16 in Hs2. replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hs2 by lia.
    apply (stk_merge bsegs m0 lo (bv_unsigned sp + -16) (bv_unsigned sp)); [exact Hst| exact Hs2| lia]. }
  assert (Hafter : rt_after RT Σ (bv_unsigned sp) lo m m0).
  { split; [exact HART0|]. split; [exact Hmi|]. split; [exact WM| exact Hstk0]. }
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. if_lit. zstep. zstep. zstep. zstep.
    apply evt_done. split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr0|]. split; [apply keeps_nil|].
    split; [rewrite gzw_wz; reflexivity|]. split; [cbn; lia|]. split; [reflexivity|]. intros g' E; discriminate. }
  (* a handle: carried to m0, its block live and addressable *)
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file.
  (* B twin: the room bound of pos + skip, for the UBSan signed-overflow checks *)
  pose proof (gz_room_ok g 0 Hgok Hroom) as Hroom0. gz_ok_parts Hgok. unfold POS_MAX in *.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. pose proof (gz_fields_past addr g inp outp nxt start skip ni no how eof past rst ao Hfields) as Ep. subst past. pose proof Hfields as (_ & _ & _ & _ & _ & Esk & _). subst skip.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m0 _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  (* the four checks' shadow bytes: mode (+24), x.pos (+16), seek (+112), skip (+104) *)
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 16) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 16) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 92) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 92) 8 ltac:(lia)); lia) ltac:(lia)) as SH3.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 112) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH4.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3.
  rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH4 ltac:(cbn; lia)) as RD4.
  rewrite Z.add_0_r in RD4. cbn [firstn skipn] in RD4.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 16) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb3 : 0 <= (addr (g_self g) + 92) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb4 : 0 <= (addr (g_self g) + 112) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  (* li a1,-1; beqz a0 *)
  zstep. zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; clear - KA Hal; lia).
  (* the shadow base, then the check on mode passes *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  + (* GZ_WRITE *)
    apply mod64_int_eq_l in K2; [|lia|lia].
    assert (Hrw : not_rw g = false) by (unfold not_rw; rewrite K2; reflexivity).
    (* the checks on x.pos and seek pass; x.pos; seek *)
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K4].
    zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf Ks.
    * (* no pending seek: x.pos *)
      apply mod64_int_eq_l in Ks; [|lia|lia].
      zstep. zstep. zstep. zstep. zstep. first [if_lit | br K6].
      (* B twin: B 0x8906c..0x8907c, pos + skip's UBSan signed-overflow check; 0x89048.. *)
      zstep. zstep. zstep. zstep. zstep. ubr KO. zstep. zstep. zstep. zstep.
      apply evt_done. split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)].
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
      split; [exact Hfr0|]. split; [apply keeps_nil|].
      split; [| split; [apply gztell_rngA; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
      rewrite gzw_wz. unfold gztell, gztell64. rewrite Hrw, Ks. f_equal; cbn; try lia.
    * (* a pending seek: x.pos + skip; the check on skip passes *)
      assert (Hp : g_past g <> 0) by (intros E; apply Ks; rewrite E; reflexivity).
      (* 1.4: past <> 0, the position alone (li a1,0; j) *)
      (* B twin: B 0x89038..0x89044, the same check of pos + 0; then 0x89048.. *)
      zstep. zstep. zstep. zstep. ubr KO. zstep. zstep. zstep. zstep.

      apply evt_done. split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)].
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
      split; [exact Hfr0|]. split; [apply keeps_nil|].
      split; [| split; [apply gztell_rngA; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
      rewrite gzw_wz. unfold gztell, gztell64. rewrite Hrw.
      replace (negb (g_past g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hp). f_equal; cbn; try lia.
  + zstep. zstep. zstep. brf K3.
    * (* neither mode: -1 *)
      zstep. zstep. zstep. zstep.
      apply evt_done. split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)].
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
      split; [exact Hfr0|]. split; [apply keeps_nil|].
      split; [| split; [apply gztell_rngA; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
      rewrite gzw_wz. f_equal.
      unfold gztell, gztell64. replace (not_rw g) with true; [reflexivity|].
      symmetry. unfold not_rw. apply negb_true_iff. apply orb_false_iff. split; apply Z.eqb_neq.
      -- unfold GZ_READ. intros E. apply K3. rewrite E. reflexivity.
      -- unfold GZ_WRITE. intros E. apply K2. rewrite E. reflexivity.
    * (* GZ_READ *)
      apply mod64_int_eq_l in K3; [|lia|lia].
      assert (Hrw : not_rw g = false) by (unfold not_rw; rewrite K3; reflexivity).
      zstep. zstep. zstep. zstep. zstep. first [if_lit | br K4].
      zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
      zstep. rewrite sx32_wz by lia.
      zstep. brf Ks.
      -- apply mod64_int_eq_l in Ks; [|lia|lia].
         zstep. zstep. zstep. zstep. zstep. first [if_lit | br K6].
         (* B twin: B 0x8906c..0x8907c, pos + skip's UBSan signed-overflow check; 0x89048.. *)
         zstep. zstep. zstep. zstep. zstep. ubr KO. zstep. zstep. zstep. zstep.
         apply evt_done. split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)].
         unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
         split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
         split; [exact Hfr0|]. split; [apply keeps_nil|].
         split; [| split; [apply gztell_rngA; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
         rewrite gzw_wz. unfold gztell, gztell64. rewrite Hrw, Ks. f_equal; cbn; try lia.
      -- assert (Hp : g_past g <> 0) by (intros E; apply Ks; rewrite E; reflexivity).
         (* 1.4: past <> 0, the position alone (li a1,0; j) *)
         (* B twin: B 0x89038..0x89044, the same check of pos + 0; then 0x89048.. *)
         zstep. zstep. zstep. zstep. ubr KO. zstep. zstep. zstep. zstep.

         apply evt_done. split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)].
         unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
         split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
         split; [exact Hfr0|]. split; [apply keeps_nil|].
         split; [| split; [apply gztell_rngA; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
         rewrite gzw_wz. unfold gztell, gztell64. rewrite Hrw.
         replace (negb (g_past g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hp). f_equal; cbn; try lia.
Qed.

Theorem gztell_okA : gztell_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                       frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gztell_stmtA, gz_contract_A, call_contract_A. intros f file Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hat _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite gret_mret. rewrite Hpc in HA.
  pose (Post := fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ) frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             c s m lo [] [] (fun _ : Z => owned f)
                             (GzContracts.res_same bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file)
                             (gztell f) s ms'
                           /\ rt_after_f RT Σ (bv_unsigned sp) lo m (ms_mem ms')).
  apply implMA_ret_cps with (P' := ASTA RT Σ (pin PMc (cfg_model cf)) Post).
  - eapply cps_conseq.
    + apply (asta_evt' RT AF Σ (pin PMc (cfg_model cf))
               (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                             t5 t6 F fc 0x88f70 m)) Post (pin_mat_stable PMc (cfg_model cf) Hms)).
      intros ms <-. exact (gztell_walk f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                             s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hlo Hsp Hfc HART Hcall Hroom Hapi).
    + intros c0 E. subst c0. exact (asta_pin RT Σ PMc _ cf HA).
    + intros c' H. exact H.
  - intros c' H. destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c' H) as [HA' Ho].
    split; [exact Ho| exists Σ; split; [exact (WalkB.asta_true RT Σ PMc _ c' HA')| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]]]]].
Qed.

End Gztell.
