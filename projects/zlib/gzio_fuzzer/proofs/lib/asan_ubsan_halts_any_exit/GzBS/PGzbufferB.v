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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB PGzeofB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS GzPotKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(* B twin: the UBSan alignment arms' low bits. *)
Lemma land7_mod_b : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

(** gzbuffer's model result, as a pure value. *)
Definition gzbuffer_v {ptr DS IS : Type} (f : option (gzst ptr DS IS)) (size : Z) : option (gzst ptr DS IS) * Z :=
  match f with
  | None => (None, -1)
  | Some g =>
      if not_rw g then (Some g, -1)
      else if negb (g_size g =? 0) then (Some g, -1)
      else if size >=? 2 ^ 31 then (Some g, -1)
      else (Some (set_want (Z.max size 8) g), 0)
  end.

(** gzbuffer changes only [want], so the potential does not grow. *)
Lemma gzbuffer_v_pot : forall {ptr DS IS : Type} (f : option (gzst ptr DS IS)) (size : Z),
  pot_keep f (fst (gzbuffer_v f size)).
Proof.
  intros ptr DS IS [g|] size; cbn [gzbuffer_v]; [| apply pot_keep_refl].
  destruct (not_rw g); [apply pot_keep_refl|]. destruct (negb (g_size g =? 0)); [apply pot_keep_refl|].
  destruct (size >=? 2 ^ 31); [apply pot_keep_refl|].
  cbn [fst]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [reflexivity| intros _; repeat split].
Qed.

Section Gzbuffer.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzbuffer = 0x883b8.
Hypothesis Hstk : 16 <= stack_of FGzbuffer.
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
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hcr0 : 0 <= cr_of FGzbuffer.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Lemma gzbuffer_ret : forall (f : option G) size, gzbuffer gops f size = gret gops (gzbuffer_v f size).
Proof.
  intros [g|] size; cbn [gzbuffer gzbuffer_v]; [| reflexivity].
  destruct (not_rw g); [reflexivity|]. destruct (negb (g_size g =? 0)); [reflexivity|].
  destruct (size >=? 2 ^ 31); reflexivity.
Qed.

(** What the handle owns is the same after gzbuffer (it sets only want). *)
Lemma gzbuffer_v_owned : forall (f : option G) size, owned (fst (gzbuffer_v f size)) = owned f.
Proof.
  intros [g|] size; cbn [gzbuffer_v]; [| reflexivity].
  destruct (not_rw g); [reflexivity|]. destruct (negb (g_size g =? 0)); [reflexivity|].
  destruct (size >=? 2 ^ 31); reflexivity.
Qed.

(** The evt stretch: from gzbuffer's entry to its return, on the restricted machine state. *)
Lemma gzbuffer_walk : forall (f : option G) (file size : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 ->
  a1 = Z_to_bv 64 size -> 0 <= size <= 32256 ->
  lo <= bv_unsigned sp - stack_of FGzbuffer -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  evt bsegs (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ) frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          c s m lo [] [] (fun r : option G * Z => owned (fst r)) (res_api f 0 file)
                          (gzbuffer_v f size) s ms'
                        /\ rt_after_f RT Σ (bv_unsigned sp) lo m (ms_mem ms'))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x883b8 m).
Proof.
  intros f file size ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Ha1 Hsz Hlo Hsp Hfc HART Hcall Hapi.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  subst a0 a1. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 16%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 16 junk [] [8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep.
  unfold keep in Kf, Kenv, KART.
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
    zstep. zstep. zstep. if_lit. zstep. zstep. zstep.
    apply evt_done. split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr0|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]| split; [cbn; lia| split; [split; [intros _; reflexivity|
      intros g1 g2 E1; discriminate]| intros g1 E1; discriminate]]]. }
  (* a handle: carried to m0, its block live and addressable *)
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
  (* the three checks' shadow bytes: mode (+24), size (+40), want (+44) *)
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 40) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 40) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 44) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 44) 8 ltac:(lia)); lia) ltac:(lia)) as SH3.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3.
  rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 40) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb3 : 0 <= (addr (g_self g) + 44) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  (* the model's case *)
  cbn [gzbuffer_v].
  replace (size >=? 2 ^ 31) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia).
  (* mv a2,a0; li a0,-1; beqz a2 *)
  zstep. zstep. zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; clear - KA Hal; lia).
  (* the shadow base, then the check on mode passes *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  (* beq taken: GZ_WRITE; else bne on GZ_READ *)
  2: (zstep; zstep; zstep; brf K3).
  2: { (* neither mode: -1 *)
       assert (Enr : not_rw g = true).
       { unfold not_rw. apply negb_true_iff. apply orb_false_iff. split; apply Z.eqb_neq.
         - unfold GZ_READ. intros E. apply K3. rewrite E. reflexivity.
         - unfold GZ_WRITE. intros E. apply K2. rewrite E. reflexivity. }
       rewrite Enr.
       zstep. zstep. zstep.
       apply evt_done. split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)].
       unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
       split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
       split; [exact Hfr0|]. split; [apply keeps_nil|].
       split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]| split; [cbn; lia| split; [apply gz_step_same; lia|
         exact Hapi]]]. }
  1: (apply mod64_int_eq_l in K2; [|lia|lia]).
  2: (apply mod64_int_eq_l in K3; [|lia|lia]; clear K2; rename K3 into K2).
  all: assert (Enr : not_rw g = false) by (unfold not_rw; rewrite K2; reflexivity).
  all: rewrite Enr.
  (* the check on size passes; size < 0 never; the size field *)
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: first [if_lit | br K4].
  all: zstep. all: br Kb.
  all: zstep. all: rewrite sx32_wz by lia.
  all: zstep. all: brf Ks.
  (* bnez taken, allocated: -1 *)
  (* (one selector block: a selector list moves its goals to the front) *)
  1, 3: (assert (Es : negb (g_size g =? 0) = true) by (apply negb_true_iff; apply Z.eqb_neq; intros E; apply Ks;
           rewrite E; reflexivity);
         rewrite Es;
         zstep; zstep; zstep;
         apply evt_done; split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter)];
         unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
         split; [split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|];
         split; [exact Hfr0|]; split; [apply keeps_nil|];
         split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]| split; [cbn; lia| split; [apply gz_step_same; lia|
           exact Hapi]]]).
  (* nothing allocated: want = max(size, 8) *)
  all: try (apply mod64_int_eq_l in Ks; [|lia|lia]).
  all: replace (negb (g_size g =? 0)) with false by (rewrite Ks; reflexivity).
  all: pose proof (keep_intro _ Hzs) as Kzs; clear Hzs.
  all: pose proof (keep_intro _ Henv0) as Kenv0; clear Henv0.
  all: pose proof (keep_intro _ Hfr0) as Kfr0; clear Hfr0.
  all: pose proof (keep_intro _ HART0) as KART0; clear HART0.
  all: pose proof (keep_intro _ Hstk0) as Kstk0; clear Hstk0.
  all: pose proof (keep_intro _ WM) as KWM; clear WM MU.
  all: pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m0) as MU2.
  all: pose proof (wmono_refl bsegs m0) as WM2.
  all: assert (Hok' : gz_ok (set_want (Z.max size 8) g)) by
         (unfold gz_ok, out_live in *; cbn [set_want g_x g_mode g_fd g_size g_want g_direct g_how g_start g_eof
            g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm g_in g_out g_path g_again];
          repeat split; try lia; try assumption).
  (* B twin: B computes add a2,a2,44 before the bltu (B 0x88474), so one more step here *)
  all: zstep. all: zstep. all: zstep. all: brf Kc.
  (* bltu taken, 8 < size: want = size; else li a1,8 and want = 8 *)
  2, 4: zstep.
  (* B twin: ... and one fewer here (no add a2,a2,44 after the branch) *)
  all: zstep. all: zstep. all: zstep. all: zstep. all: first [if_lit | br K5].
  all: zstep. all: zstep.
  all: zstep. all: zstep. all: zstep.
  all: unfold keep in Kzs, Kenv0, Kfr0, KART0, Kstk0, KWM.
  all: first [ replace (Z_to_bv 64 size) with (Z_to_bv 64 (Z.max size 8)) in Hhead by (f_equal; lia)
             | replace (Z_to_bv 64 8) with (Z_to_bv 64 (Z.max size 8)) in Hhead by (f_equal; lia) ].
  all: destruct (head_storeA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                   Hlaws zrd_frame
                   zri_frame RT AF Σ c s m _ _ g (set_want (Z.max size 8) g) sp tp lo nxt inp outp start skip ni no
                   ti to how eof past rst ao pad0 pad1 p1 p2 Kfr0 KWM Kenv0 Htp Hlive Hcl Hcf Hbd KART0 Kstk0 ltac:(lia) Hin Kzs
                   Hfields Hmem Hz Hdisj Hrng MU2 WM2 ltac:(assumption) Hhead Hfields
                   eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hok' Hnz
                   ltac:(unfold GZ_STATE_SIZE; lia)) as (Henv1 & Hfr1 & Hgzf1 & Hafter1).
  all: apply evt_done; split; [| exact (rt_after_f_of _ _ _ _ _ _ Hafter1)].
  all: unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|].
  all: cbn [fst]; split; [exact Henv1|]; split; [exact Hfr1|]; split; [apply keeps_nil|].
  all: split; [unfold res_file; cbn [fst snd]; split; [rewrite gzw_wz; reflexivity| exact Hgzf1]|
              split; [cbn; lia| split; [apply gz_step_want| apply api_ok_want; [exact Hapi| lia| exact Ks]]]].
Qed.

Theorem gzbuffer_okA : gzbuffer_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                         frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzbuffer_stmtA, gz_contract_A, call_contract_A. intros f file size Hsz Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv [Hat Ha1] _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite gzbuffer_ret, gret_mret. rewrite Hpc in HA.
  pose (Post := fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ) frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             c s m lo [] [] (fun r : option G * Z => owned (fst r)) (res_api f 0 file)
                             (gzbuffer_v f size) s ms'
                           /\ rt_after_f RT Σ (bv_unsigned sp) lo m (ms_mem ms')).
  apply implMA_ret_cps with (P' := ASTA RT Σ (pin PMc (cfg_model cf)) Post).
  - eapply cps_conseq.
    + apply (asta_evt' RT AF Σ (pin PMc (cfg_model cf))
               (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                             t5 t6 F fc 0x883b8 m)) Post (pin_mat_stable PMc (cfg_model cf) Hms)).
      intros ms <-. exact (gzbuffer_walk f file size ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Ha1 Hsz Hlo Hsp Hfc HART Hcall
                             Hapi).
    + intros c0 E. subst c0. exact (asta_pin RT Σ PMc _ cf HA).
    + intros c' H. exact H.
  - intros c' H. destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c' H) as [HA' Ho].
    split; [exact Ho| exists Σ; split; [
      apply (WalkB.asta_mono RT Σ (fun _ => True) _ _ c' (WalkB.asta_true RT Σ PMc _ c' HA'));
      intros ms0 [HP0 Ha0]; split; [| exact Ha0];
      eapply gz_post_R; [exact HP0| intros m0 v0 Hr0; split; [exact Hr0| exact (gzbuffer_v_pot f size)]]
    | split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia| rewrite (gzbuffer_v_owned f size); exact (live_keep_refl _ _ _)]]]]]]].
Qed.

End Gzbuffer.
