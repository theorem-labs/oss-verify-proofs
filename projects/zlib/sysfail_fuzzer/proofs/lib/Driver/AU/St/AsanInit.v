(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AsanInit to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AS/AsanInit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import PropExec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import CatExec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import CatSim. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import SeqExec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import StoreOk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import StreamSim. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import StepTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import ShapeAlgU2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AgentLib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import StartupAux. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import RefLayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import ArgvEnv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AsanAcct. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AsanAcctShape. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlacement. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import BackingAlgebra.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanSound.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AsanCeil.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanResxInit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Mem Arr.
 
From Stdlib Require Import Zify.
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.
 
Local Ltac Stdlib.micromega.Lia.lia ::=
  first [ intros; Zify.zify_pre_hook; zify_elim_let; zify_op; (Zify.zify_iter_specs); Zify.zify_saturate; Zify.zify_post_hook; xlia zchecker
        | Zify.zify; xlia zchecker ].

 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Local Notation uE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanSound.APS.uE.

 
Definition LIMIT : Z := source_alloc_limit.

 
Record img_facts (segs : list Segment) (A : atable) (ph : PhdrInfo) : Prop := IMG_FACTS {
  if_ph    : ph_addr_z A = Z.of_N (ph_addr ph) /\ ph_ent_z A = Z.of_N (ph_ent ph) /\ ph_num_z A = Z.of_N (ph_num ph);
  if_hull  : 0 <= img_lo A <= img_hi A /\ img_hi A <= 2 ^ 32 /\ img_lo A mod 4096 = 0 /\ img_hi A mod 4096 = 0;
  if_top   : reserved_top (segments_reserved segs) = img_hi A;
  if_res   : Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A)
                    (segments_reserved segs);
  if_sizes : sum_sizes (segments_reserved segs) = img_hi A - img_lo A;
  if_rw    : (0 <= rw_lo A /\ 0 <= rw_len A /\ rw_lo A + rw_len A < 2 ^ 64)
             /\ forall m (x : word), rw_lo A <= bv_unsigned x < rw_lo A + rw_len A -> wview segs m x <> None;
  if_shadow : 0 <= shadow_off A <= 2 ^ 47
}.

 
Lemma sum_sizes_app : forall l1 l2, sum_sizes (l1 ++ l2) = sum_sizes l1 + sum_sizes l2.
Proof. induction l1 as [|x l1 IH]; intros l2; cbn [app sum_sizes]; [lia | rewrite IH; lia]. Qed.

Lemma u64s_slice : forall ws j, (j < length ws)%nat ->
  firstn 8 (skipn (8 * j) (Arr.u64s ws)) = Mem.le8 (nth j ws (Z_to_bv 64 0)).
Proof.
  induction ws as [|w ws IH]; intros j Hj; [cbn in Hj; lia|]. cbn [Arr.u64s].
  destruct j as [|j].
  - rewrite Nat.mul_0_r, skipn_O, firstn_app, Mem.length_le8.
    rewrite firstn_all2 by (rewrite Mem.length_le8; lia). replace (8 - 8)%nat with 0%nat by lia.
    cbn [firstn nth]. apply app_nil_r.
  - rewrite skipn_app, Mem.length_le8. rewrite skipn_all2 by (rewrite Mem.length_le8; lia).
    replace (8 * Datatypes.S j - 8)%nat with (8 * j)%nat by lia. cbn [app nth]. apply IH. cbn in Hj. lia.
Qed.

Lemma flat_pairs_nth : forall (es : list (word * word)) i, (i < length es)%nat ->
  nth (2 * i) (flat_map (fun e : word * word => [fst e; snd e]) es) (Z_to_bv 64 0) = fst (nth i es (Z_to_bv 64 0, Z_to_bv 64 0))
  /\ nth (2 * i + 1) (flat_map (fun e : word * word => [fst e; snd e]) es) (Z_to_bv 64 0) = snd (nth i es (Z_to_bv 64 0, Z_to_bv 64 0)).
Proof.
  induction es as [|e es IH]; intros i Hi; [cbn in Hi; lia|]. cbn [flat_map].
  destruct i as [|i]; [split; reflexivity|].
  replace (2 * Datatypes.S i)%nat with (Datatypes.S (Datatypes.S (2 * i))) by lia. replace (2 * Datatypes.S i + 1)%nat with (Datatypes.S (Datatypes.S (2 * i + 1))) by lia.
  cbn [app nth]. apply IH. cbn in Hi. lia.
Qed.

Lemma flat_pairs_length : forall (es : list (word * word)),
  length (flat_map (fun e : word * word => [fst e; snd e]) es) = (2 * length es)%nat.
Proof. induction es as [|e es IH]; cbn [flat_map length app]; [reflexivity | rewrite IH; lia]. Qed.

Section Init.
  Variable segs : list Segment.
  Variable A : atable.
  Variable ph : PhdrInfo.
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Local Notation argv := (in_argv inp).
  Local Notation envp := (in_envp inp).
  Local Notation uid := (in_uid inp).
  Local Notation gid := (in_gid inp).
  Local Notation hw := (in_hwcap inp).
  Local Notation execfn := (in_execfn inp).
  Local Notation top := (ed_top draw).
  Local Notation rz := (kb_rseq (in_kernel inp)).

  Hypothesis IMG : img_facts segs A ph.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk segs brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
  Hypothesis Huid : valid_id uid.
  Hypothesis Hhw : valid_hwcap hw.
  Variable lim : Z.
  Hypothesis Hlim : LIMIT <= lim.

  Definition entry0 : word := Z_to_bv 64 (a_entry A).
  Definition FULL0 : word -> option byte := wrap_mem inp mbase ph entry0 sp draw.
  Let img := entry_stack_image inp mbase ph entry0 sp draw.
  Let usp := bv_unsigned sp.
  Let TOP := bv_unsigned top.
  Let argc := Z.of_nat (length argv).
  Let envc := Z.of_nat (length envp).
  Let L0 := Z.of_nat (length (nth 0 argv [])).
  Let L1 := Z.of_nat (length (nth 1 argv [])).
  Let SB := InitMem.str_base top argv envp execfn.
  Let rbit : Z := if rz then 1 else 0.
   
  Let W := (argc + envc + 3) mod 2 + 4 * rbit.
  Definition AE0 : list (word * word) :=
    auxv_entries (launch_auxv inp sp mbase) ph entry0 uid gid hw
      (Z_to_bv 64 (InitMem.rnd_addr rz sp argv envp)) (Z_to_bv 64 (InitMem.xfn_base top argv envp execfn)).

  Definition vals0 : list word :=
    [Z_to_bv 64 (usp / 32768); Z_to_bv 64 argc; Z_to_bv 64 envc; Z_to_bv 64 L0; Z_to_bv 64 W;
     Z_to_bv 64 (bv_unsigned brk0 / 4096); Z_to_bv 64 ((usp mod 4096) / 16); Z_to_bv 64 L1; uid; hw;
     Z_to_bv 64 ((usp mod 32768) / 4096)].    
   
  Definition blobs0 (k : nat) : list byte :=
    if Nat.eqb k K_RND then at_random_bytes (ed_random draw)
    else if Nat.eqb k K_STR then word_to_le_bytes 8 (Z_to_bv 64 SB)
    else if Nat.eqb k K_GID then word_to_le_bytes 8 gid
    else if Nat.leb 28 k then word_to_le_bytes 8 (snd (nth (k - 28) AE0 (Z_to_bv 64 0, Z_to_bv 64 0)))
    else [].
  Definition E0 : env := Env (fun n => nth n vals0 (Z_to_bv 64 0)) blobs0.

   
  Definition argH0 (E : env) (a : word) : bool :=
    let z := bv_unsigned a in
    (((usp + 8 * argc + 16 <=? z) && (z <? usp + 8 * argc + 8 * envc + 24))
     || ((SB <=? z) && (z <? TOP)))%bool.

  Definition SINV0 (E : env) (M : word -> option byte) : Prop :=
    (forall n, (n < NX0)%nat -> ev E n = ev E0 n)
    /\ (forall a, argH0 E a = true -> M a = FULL0 a)
    /\ eb E = eb E0.

   
  Lemma Hlo' : (sp_window_lo <= bv_unsigned sp)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hhi' : (bv_unsigned sp <= sp_window_hi)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hal' : (bv_unsigned sp mod 16 = 0)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hav0 : (0 < length argv)%nat. Proof. destruct Hva as [[? ?] _]; lia. Qed.

  Lemma len_av : 1 <= argc <= 1024.
  Proof. unfold argc. destruct Hva as [H _]. lia. Qed.
  Lemma len_ev : 0 <= envc <= 256.
  Proof. unfold envc. destruct Hve as [H _]. lia. Qed.
  Lemma usp_lo : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR <= usp.
  Proof. unfold usp. destruct Hsp as [H _]. exact H. Qed.
  Lemma usp_al : usp mod 16 = 0.
  Proof. unfold usp. destruct Hsp as (_ & _ & H). exact H. Qed.

   
  Lemma GEO : InitMem.geom_ok rz sp top argv envp execfn.
  Proof. exact (InitMem.geom_of_launch Sv48 inp sp brk0 mbase draw LOK). Qed.
  Lemma TOP_hi : TOP <= sp_window_hi.
  Proof. exact (InitMem.top_of_launch inp sp brk0 mbase draw LOK). Qed.
  Lemma img_len : Z.of_nat (length img) = TOP - usp.
  Proof. exact (InitMem.img_length (launch_auxv inp sp mbase) ph entry0 sp top argv envp execfn uid gid hw draw GEO). Qed.

  Lemma head_eq : InitMem.head_len rz argv envp = 8 * argc + 8 * envc + 472 + 8 * W.
  Proof.
    rewrite InitMem.head_len_eq. unfold InitMem.gap_len, block_items, auxv_count, InitMem.argc, InitMem.envc, W, rbit, argc, envc.
    rewrite Nat2Z.inj_mul, Nat2Z.inj_mod. rewrite !Nat2Z.inj_add. destruct (kb_rseq (in_kernel inp)); cbn [Z.of_nat Pos.of_succ_nat]; lia.
  Qed.

  Lemma W_range : 0 <= W <= 5.
  Proof. unfold W, rbit. pose proof (Z.mod_pos_bound (argc + envc + 3) 2 ltac:(lia)). destruct (kb_rseq (in_kernel inp)); lia. Qed.

  Lemma SB_lo : usp + 8 * argc + 8 * envc + 472 + 8 * W <= SB.
  Proof. pose proof (InitMem.str_base_ge rz sp top argv envp execfn GEO) as G. rewrite head_eq in G. unfold usp, SB. lia. Qed.

  Lemma tab_av : L0 + 1 <= total_arg_bytes argv.
  Proof.
    generalize Hav0. unfold L0. generalize (in_argv inp) as l. intros [|s0 rest] H0; [cbn in H0; lia|].
    rewrite InitMem.total_arg_bytes_cons. pose proof (InitMem.total_arg_bytes_nonneg rest). cbn [nth]. lia.
  Qed.

  Lemma SB_hi : SB + L0 + 10 <= TOP.
  Proof.
    unfold SB, InitMem.str_base. rewrite InitMem.lsb_eq. pose proof tab_av. pose proof (InitMem.total_arg_bytes_nonneg envp).
    unfold TOP. lia.
  Qed.

  Lemma SB_bnd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR <= SB /\ SB + L0 + 10 <= 2 ^ 47.
  Proof.
    pose proof SB_lo as A1. pose proof SB_hi as A2. pose proof TOP_hi as A3. pose proof usp_lo as A4. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *.
    pose proof len_av as A5. pose proof len_ev as A6. pose proof W_range as A7. unfold sp_window_hi in A3.
    clearbody SB TOP W. clear - A1 A2 A3 A4 A5 A6 A7. lia.
  Qed.

  Lemma usp_hi : usp + 480 <= 2 ^ 47.
  Proof. pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi. pose proof len_av. pose proof len_ev. pose proof W_range. unfold sp_window_hi in *. unfold L0 in *. lia. Qed.

  Lemma usp_fit : usp + Z.of_nat (length img) <= 2 ^ 47.
  Proof. rewrite img_len. pose proof TOP_hi. unfold sp_window_hi in *. lia. Qed.

  Lemma rnd_eq : InitMem.rnd_addr rz sp argv envp = usp + 8 * argc + 8 * envc + 456 + 8 * W.
  Proof. unfold InitMem.rnd_addr. rewrite head_eq. unfold usp. lia. Qed.

   
  Lemma brk_range : img_hi A <= bv_unsigned brk0 <= img_hi A + BRK_ASLR /\ bv_unsigned brk0 mod 4096 = 0.
  Proof.
    destruct Hbrk as (H1 & H2 & H3). unfold brk_aslr_max in H2. unfold page_size in H3.
    rewrite (if_top _ _ _ IMG) in H1, H2. unfold BRK_ASLR. lia.
  Qed.

   
  Lemma uE0 :
    uE E0 (EVar V_S1) = usp / 32768 /\ uE E0 (EVar V_S2) = (usp mod 4096) / 16
    /\ uE E0 (EVar V_ARGC) = argc /\ uE E0 (EVar V_ENVC) = envc /\ uE E0 (EVar V_L0) = L0
    /\ uE E0 (EVar V_W) = W /\ uE E0 (EVar V_BRK) = bv_unsigned brk0 / 4096.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    pose proof (u64_range brk0) as [B1 B2].
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva ltac:(destruct Hva as [Hl _]; lia)). lia. }
    unfold uE. cbn [edenot E0 ev nth vals0 V_S1 V_S2 V_ARGC V_ENVC V_L0 V_W V_BRK].
    rewrite !u64_lit by lia. repeat split; reflexivity.
  Qed.
   
  Lemma uE0_sp : uE E0 (EVar V_SP) = (usp mod 32768) / 4096.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. unfold uE. cbn [edenot E0 ev nth vals0 V_SP]. rewrite u64_lit by lia. reflexivity.
  Qed.

  Lemma L1_range : 0 <= L1 <= 131071.
  Proof.
    unfold L1. destruct (Nat.lt_ge_cases 1 (length argv)) as [Hl|Hl].
    - pose proof (valid_argv_str_len argv 1 Hva Hl). lia.
    - rewrite nth_overflow by lia. cbn. lia.
  Qed.

  Lemma uE0_L1 : uE E0 (EVar V_L1) = L1.
  Proof. pose proof L1_range. unfold uE. cbn [edenot E0 ev nth vals0 V_L1]. rewrite u64_lit by lia. reflexivity. Qed.

  Lemma edenot_uid : uid = edenot E0 (EVar V_UID).
  Proof. reflexivity. Qed.
  Lemma uE0_uid : uE E0 (EVar V_UID) = bv_unsigned uid.
  Proof. reflexivity. Qed.
  Lemma edenot_hw : hw = edenot E0 (EVar V_HW).
  Proof. reflexivity. Qed.
  Lemma uE0_hw : uE E0 (EVar V_HW) = bv_unsigned hw.
  Proof. reflexivity. Qed.
  Lemma hw_range : 0 <= bv_unsigned hw <= 0x40027F.
  Proof. destruct Hhw as [-> | ->]; (split; [apply bv_unsigned_in_range|]); vm_compute; intros H; discriminate H. Qed.

  Lemma u_e_sp0 : uE E0 e_sp0 = usp.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & U2 & _). pose proof uE0_sp as U9.
    unfold e_sp0, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U2, U9.
    clear - H H0 H1. rewrite !Z.mod_small by lia. lia.
  Qed.
   
  Lemma u_e_pd : uE E0 e_pd = usp - usp mod 4096.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & _). pose proof uE0_sp as U9.
    unfold e_pd, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U9.
    clear - H H0 H1. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma edenot_e_sp0 : edenot E0 e_sp0 = sp.
  Proof. apply bv_eq. exact u_e_sp0. Qed.

   
  Lemma argH0_high : forall E a, argH0 E a = true -> CEIL <= bv_unsigned a.
  Proof.
    intros E a H. unfold argH0 in H. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof SB_lo. pose proof len_av. pose proof len_ev. pose proof W_range.
    unfold CEIL.
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H; lia.
  Qed.

  Lemma argH0_agree : forall E E' a, env_agree NX0 E E' -> argH0 E a = argH0 E' a.
  Proof. reflexivity. Qed.

  Lemma SINV0_frame : forall E M M', (forall a, argH0 E a = true -> M' a = M a) -> SINV0 E M -> SINV0 E M'.
  Proof.
    intros E M M' Hf [H1 [H2 H3]]. split; [exact H1|]. split; [|exact H3].
    intros a Ha. rewrite (Hf a Ha). apply H2. exact Ha.
  Qed.

  Lemma SINV0_agree : forall E E' M, env_agree NX0 E E' -> SINV0 E M -> SINV0 E' M.
  Proof.
    intros E E' M [Hag Hb] [H1 [H2 H3]]. split; [|split; [exact H2| rewrite <- Hb; exact H3]]. intros n Hn. rewrite <- (Hag n) by (unfold NX0 in *; lia). apply H1. exact Hn.
  Qed.

   
  Lemma argH0_high2 : forall E M a, SINV0 E M -> argH0 E a = true -> uE E e_sp0 <= bv_unsigned a.
  Proof.
    intros E M a [HE _] H.
    assert (U : uE E e_sp0 = uE E0 e_sp0).
    { unfold e_sp0, uE. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit. cbn [edenot].
      rewrite !HE by (unfold NX0, V_S1, V_S2, V_SP; lia). reflexivity. }
    rewrite U, u_e_sp0. unfold argH0 in H. pose proof SB_lo. pose proof len_av. pose proof len_ev. pose proof W_range.
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H; lia.
  Qed.

  Lemma u_sp8 : uE E0 (eadd (escale 4096 (EVar V_S1)) (eadd (escale 2 (EVar V_S2)) (escale 512 (EVar V_SP)))) = usp / 8.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & U2 & _). pose proof uE0_sp as U9.
    unfold eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U2, U9.
    clear - H H0 H1. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_envp : uE E0 e_envp = usp + 8 * argc + 16.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. destruct uE0 as (_ & _ & U3 & _).
    pose proof u_e_sp0 as US. unfold e_envp, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite US, U3.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_auxv : uE E0 e_auxv = usp + 8 * argc + 8 * envc + 24.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. destruct uE0 as (_ & _ & _ & U4 & _).
    pose proof u_e_envp as UE. unfold e_auxv, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite UE, U4.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma eb0_str : eb E0 K_STR = word_to_le_bytes 8 (Z_to_bv 64 SB).
  Proof. reflexivity. Qed.

  Lemma u_e_str0 : uE E0 e_str0 = SB.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    unfold e_str0, uE. cbn [edenot]. unfold blob_val, blob_bytes. cbv beta iota zeta. rewrite eb0_str.
    rewrite (slice_word_bytes 8 (Z.to_nat 0) 8 (Z_to_bv 64 SB)) by lia.
    change (2 ^ (8 * Z.of_nat (Z.to_nat 0))) with 1. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Z.div_1_r.
    rewrite (u64_lit SB) by (unfold sp_window_hi, L0 in *; lia). rewrite (Z.mod_small SB) by (unfold sp_window_hi, L0 in *; lia).
    apply u64_lit. unfold sp_window_hi, L0 in *; lia.
  Qed.

  Lemma u_e_str1 : uE E0 e_str1 = SB + L0 + 1.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof SB_hi. pose proof TOP_hi. pose proof SB_lo.
    destruct uE0 as (_ & _ & _ & _ & U5 & _).
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    pose proof u_e_str0 as US. unfold e_str1, eadd, eaddz, uE in *. rewrite !mkAlu_denot, !edenot_lit.
    rewrite !u_add64.
    rewrite (u64_lit 1) by lia.
    rewrite US, U5.
    pose proof SB_bnd as SBB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *.
    rewrite (Z.mod_small (L0 + 1)) by lia.
    rewrite (Z.mod_small (SB + (L0 + 1))) by (clear - SBB HL0; lia).
    lia.
  Qed.

  Lemma u_e_atrandom : uE E0 e_atrandom = InitMem.rnd_addr rz sp argv envp.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    destruct uE0 as (_ & _ & _ & _ & _ & U6 & _). rewrite rnd_eq.
    pose proof u_e_auxv as UA. unfold e_atrandom, eadd, eaddz, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by (unfold sp_window_hi, L0 in *; lia). rewrite UA, U6.
    rewrite !Z.mod_small by (unfold sp_window_hi, L0 in *; lia). lia.
  Qed.

  Lemma u_e_atr8 : uE E0 e_atr8 = usp / 8 + argc + envc + W.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    destruct uE0 as (U1 & U2 & U3 & U4 & U5 & U6 & U7). pose proof u_sp8 as U8.
    unfold e_atr8, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia.
    rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit, !u_add64, !u_mul64, !u64_lit in U8 by lia.
    rewrite U1, U2, U3, U4, U6 in *.
     
    rewrite U8. clear U8 U1 U2 U5 U7.
    rewrite (Z.mod_small (envc + W)) by lia. rewrite (Z.mod_small (argc + (envc + W))) by lia. rewrite Z.mod_small by lia. lia.
  Qed.

   
   
   

  Definition R0 : bvmap 5 word := regupd (regupd bvmap_empty 10 (Z_to_bv 64 0)) 2 sp.
  Definition model0 : Model :=
    with_vdso (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso draw)) (init_model (segments_reserved segs) brk0 mbase sp lim inp).

  Let cs0 := init_acs_of rz A.
  Let hid0 := hid A argH0 E0 cs0 model0.
  Let Mr0 := Mr A argH0 E0 cs0 model0 FULL0.

  Lemma model0_facts :
    m_halted model0 = None /\ m_fds model0 = fds_std /\ m_tid model0 = None
    /\ vm_maps (m_vmmaps model0) = []
    /\ vm_noaccess (m_vmmaps model0) = [] /\ m_vm_lazy model0 = [] /\ m_vm_materialized model0 = []
    /\ vm_limit (m_vmmaps model0) = lim /\ vm_brk (m_vmmaps model0) = brk0 /\ vm_start_brk (m_vmmaps model0) = brk0
    /\ vm_mmap_base (m_vmmaps model0) = mbase /\ eager_used model0 = 0 /\ vm_init_sp (m_vmmaps model0) = sp.
  Proof. repeat split; reflexivity. Qed.

  Lemma model0_res : exists rx : list (word * word),
    vm_reserved (m_vmmaps model0) = segments_reserved segs ++ rx
    /\ Forall resx_ok rx /\ (length rx <= RESX_N)%nat /\ sum_sizes rx <= RESX_BYTES
    /\ incl (vdso_reserved (m_kernel model0) (vdso_top (m_vmmaps model0))) (vm_reserved (m_vmmaps model0)).
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. destruct Hmb as (M1 & M2 & M3).
    assert (HA : MBASE_MIN <= bv_unsigned mbase) by (unfold MBASE_MIN, mmap_base_min in *; lia).
    assert (HB : CEIL + (- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STK_OFF) <= bv_unsigned sp <= TOPMAX + (- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STK_OFF)) by (unfold CEIL, TOPMAX, usp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STK_OFF in *; lia).
    destruct (resx_init (segments_reserved segs) brk0 mbase sp lim inp HA HB) as (E1 & E2 & E3 & E4 & E5).
    eexists. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. exact E5.
  Qed.

   
  Lemma atop0 : atop model0 = usp - 8388608.
  Proof. reflexivity. Qed.

   
  Lemma hid0_eq : forall a : word, hid0 a = (argH0 E0 a || negb (APS.in_hull A (bv_unsigned a) || (usp - 8388608 <=? bv_unsigned a)))%bool.
  Proof.
    intros a. unfold hid0, hid, vis. rewrite atop0. destruct model0_facts as (_&_&_&Hm&Hn&Hl&_). rewrite Hm. cbn [in_ivs existsb andb].
    rewrite orb_false_r. reflexivity.
  Qed.

  Lemma Mr0_visible : forall a : word, usp - 8388608 <= bv_unsigned a -> argH0 E0 a = false -> Mr0 a = FULL0 a.
  Proof.
    intros a Hc Ha. unfold Mr0, Mr, mrestrict. fold hid0. rewrite hid0_eq, Ha.
    replace (usp - 8388608 <=? bv_unsigned a) with true by (symmetry; apply Z.leb_le; exact Hc). rewrite orb_true_r. reflexivity.
  Qed.

   
  Let wlo := stack_window_lo (in_kernel inp) mbase draw.
  Lemma wlo_facts : usp - LinuxProcessSemantics.LinuxProcessSem.State.stack_max_size <= wlo <= usp + 2244095 - LinuxProcessSemantics.LinuxProcessSem.State.stack_max_size.
  Proof.
    split; [exact (InitMem.stack_window_lo_ge_sp inp sp brk0 mbase draw LOK)|].
    exact (InitMem.stack_window_lo_valid inp sp brk0 mbase draw VLAUNCH LOK).
  Qed.

  Lemma FULL0_at : forall a : word,
    FULL0 a = if (Z.leb usp (bv_unsigned a)) then
                (if Z.ltb (bv_unsigned a - usp) (Z.of_nat (length img))
                 then nth_error img (Z.to_nat (bv_unsigned a - usp)) else None)
              else if Z.leb wlo (bv_unsigned a) then Some (Z_to_bv 8 0) else None.
  Proof. intros a. exact (InitMem.init_at inp mbase ph entry0 sp draw a). Qed.

  Lemma FULL0_win : forall a : word, usp - STKW <= bv_unsigned a < usp -> FULL0 a = Some (Z_to_bv 8 0).
  Proof.
    intros a Ha. pose proof wlo_facts. unfold LinuxProcessSemantics.LinuxProcessSem.State.stack_max_size in *. rewrite FULL0_at. unfold STKW in Ha.
    replace (Z.leb usp (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb wlo (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  Qed.

  Lemma FULL0_low : forall a : word, bv_unsigned a < usp - 8388608 -> FULL0 a = None.
  Proof.
    intros a Ha. pose proof wlo_facts. unfold LinuxProcessSemantics.LinuxProcessSem.State.stack_max_size in *. rewrite FULL0_at.
    replace (Z.leb usp (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb wlo (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  Qed.

  Lemma FULL0_blk : forall a : word, usp <= bv_unsigned a < TOP -> exists b, FULL0 a = Some b.
  Proof.
    intros a Ha. pose proof img_len. rewrite FULL0_at.
    replace (Z.leb usp (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a - usp) (Z.of_nat (length img))) with true by (symmetry; apply Z.ltb_lt; lia).
    destruct (nth_error img (Z.to_nat (bv_unsigned a - usp))) as [b|] eqn:E; [exists b; reflexivity|].
    apply nth_error_None in E. lia.
  Qed.

  Lemma img_bytes : Mem.bytes_at segs FULL0 usp img.
  Proof.
    pose proof usp_fit. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *.
    exact (InitMem.init_stack_bytes segs inp mbase ph entry0 sp draw ltac:(fold img; unfold usp in *; lia)).
  Qed.

  Lemma pieces :
    Mem.bytes_at segs FULL0 usp (Mem.le8 (Z_to_bv 64 (InitMem.argc argv))) /\
    Mem.bytes_at segs FULL0 (usp + 8) (Arr.u64s (InitMem.argv_ptrs top argv envp execfn ++ [Z_to_bv 64 0])) /\
    Mem.bytes_at segs FULL0 (InitMem.envp_addr sp argv)
      (Arr.u64s (InitMem.envp_ptrs top argv envp execfn) ++ Mem.le8 (Z_to_bv 64 0)
       ++ Arr.u64s (InitMem.auxv_words (launch_auxv inp sp mbase) ph entry0 sp top argv envp execfn uid gid hw)) /\
    Mem.bytes_at segs FULL0 (InitMem.auxv_addr sp argv envp)
      (Arr.u64s (InitMem.auxv_words (launch_auxv inp sp mbase) ph entry0 sp top argv envp execfn uid gid hw)) /\
    Mem.bytes_at segs FULL0 (InitMem.rnd_addr rz sp argv envp) (at_random_bytes (ed_random draw)) /\
    Mem.bytes_at segs FULL0 SB (flatten_strings argv) /\
    Mem.bytes_at segs FULL0 (InitMem.env_base top argv envp execfn) (flatten_strings envp) /\
    Mem.bytes_at segs FULL0 (InitMem.xfn_base top argv envp execfn) (execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8).
  Proof. exact (InitMem.img_pieces segs (launch_auxv inp sp mbase) ph entry0 sp top argv envp execfn uid gid hw draw FULL0 img_bytes GEO). Qed.

  Lemma full_of_bytes : forall off bs, usp <= off -> off + Z.of_nat (length bs) <= TOP ->
    Mem.bytes_at segs FULL0 off bs ->
    forall i, (i < length bs)%nat -> FULL0 (Z_to_bv 64 (off + Z.of_nat i)) = Some (nth i bs (Z_to_bv 8 0)).
  Proof.
    intros off bs Hlo Hhi (_ & _ & H) i Hi. pose proof TOP_hi. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *.
    specialize (H i Hi). unfold Mem.mrd, Mem.wa in H.
    destruct (FULL0_blk (Z_to_bv 64 (off + Z.of_nat i))) as [b Hb]; [rewrite u64_lit; unfold sp_window_hi in *; lia|].
    rewrite Hb in H |- *.
    assert (En : nth_error bs i = Some (nth i bs (Z_to_bv 8 0))) by (apply nth_error_nth'; exact Hi).
    rewrite En in H. exact H.
  Qed.

  Lemma rdn_Mr0 : forall off bs, usp <= off -> off + Z.of_nat (length bs) <= TOP ->
    (forall x : word, off <= bv_unsigned x < off + Z.of_nat (length bs) -> argH0 E0 x = false) ->
    Mem.bytes_at segs FULL0 off bs ->
    rdn segs Mr0 (Z_to_bv 64 off) (length bs) = Some bs.
  Proof.
    intros off bs Hlo Hhi Hvis B. pose proof TOP_hi. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *.
    apply rdn_pointwise; [reflexivity | rewrite u64_lit; unfold sp_window_hi in *; lia |].
    intros j Hj. rewrite u64_lit by (unfold sp_window_hi in *; lia).
    rewrite Mr0_visible; [| rewrite u64_lit; unfold sp_window_hi in *; lia | apply Hvis; rewrite u64_lit; unfold sp_window_hi in *; lia].
    exact (full_of_bytes off bs Hlo Hhi B j Hj).
  Qed.

  Lemma adenot_SA : forall E b k, adenot E (SA b k) = Z_to_bv 64 (bv_unsigned (edenot E b) + k).
  Proof. intros. unfold adenot, v_addi. cbn [a_base a_off]. apply bv_eq. rewrite !Z_to_bv_unsigned. reflexivity. Qed.

  Lemma split_u : forall E e b k, split_lit e = (b, k) -> 0 <= k -> k <= uE E e ->
    bv_unsigned (edenot E b) + k = uE E e.
  Proof.
    intros E e b k Hs Hk Hle. unfold uE in *. rewrite (split_lit_denot E e b k Hs) in Hle |- *.
    pose proof (u64_range (edenot E b)) as Rb.
    rewrite Z_to_bv_unsigned in Hle |- *. unfold bv_wrap, bv_modulus in *. change (2 ^ Z.of_N 64) with (2 ^ 64) in *.
    destruct (Z_lt_le_dec (bv_unsigned (edenot E b) + k) (2 ^ 64)).
    - rewrite Z.mod_small by lia. reflexivity.
    - exfalso.
      assert ((bv_unsigned (edenot E b) + k) mod 2 ^ 64 = bv_unsigned (edenot E b) + k - 2 ^ 64).
      { replace (bv_unsigned (edenot E b) + k) with ((bv_unsigned (edenot E b) + k - 2 ^ 64) + 1 * 2 ^ 64) at 1 by lia.
        rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
      lia.
  Qed.

   
  Lemma kw_le8 : forall b k v off,
    Mem.bytes_at segs FULL0 off (Mem.le8 (edenot E0 v)) ->
    bv_unsigned (edenot E0 b) + k = off -> usp <= off -> off + 8 <= TOP ->
    (forall x : word, off <= bv_unsigned x < off + 8 -> argH0 E0 x = false) ->
    kentry_ok segs E0 Mr0 (KWord (SA b k) 8 v).
  Proof.
    intros b k v off B Hw Hlo Hhi Hvis. pose proof TOP_hi. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof (u64_range (edenot E0 b)).
    cbn [kentry_ok]. split; [lia|].
    split; [unfold flat, estart; cbn [a_base a_off]; change (Z.of_nat 8) with 8; unfold sp_window_hi in *; lia|].
    rewrite adenot_SA, Hw.
    assert (Hh' : off + Z.of_nat (length (Mem.le8 (edenot E0 v))) <= TOP) by (rewrite Mem.length_le8; lia).
    assert (Hv' : forall x : word, off <= bv_unsigned x < off + Z.of_nat (length (Mem.le8 (edenot E0 v))) -> argH0 E0 x = false)
      by (intros x Hx; apply Hvis; rewrite Mem.length_le8 in Hx; lia).
    pose proof (rdn_Mr0 off (Mem.le8 (edenot E0 v)) Hlo Hh' Hv' B) as R.
    rewrite Mem.length_le8 in R. exact R.
  Qed.

   
  Lemma kw_u64s : forall b k v off ws j,
    Mem.bytes_at segs FULL0 off (Arr.u64s ws) -> (j < length ws)%nat ->
    nth j ws (Z_to_bv 64 0) = edenot E0 v ->
    bv_unsigned (edenot E0 b) + k = off + 8 * Z.of_nat j -> usp <= off -> off + 8 * Z.of_nat (length ws) <= TOP ->
    (forall x : word, off + 8 * Z.of_nat j <= bv_unsigned x < off + 8 * Z.of_nat j + 8 -> argH0 E0 x = false) ->
    kentry_ok segs E0 Mr0 (KWord (SA b k) 8 v).
  Proof.
    intros b k v off ws j B Hj Hv Hw Hlo Hhi Hvis.
    pose proof (InitMem.bytes_at_slice segs FULL0 off (Arr.u64s ws) (8 * j) 8 B ltac:(rewrite Arr.u64s_length; lia)) as S.
    rewrite (u64s_slice ws j Hj), Hv in S.
    apply (kw_le8 b k v (off + Z.of_nat (8 * j))); [exact S | lia | lia | lia | intros x Hx; apply Hvis; lia].
  Qed.

   
  Lemma kb_at : forall b k n kk off,
    Mem.bytes_at segs FULL0 off (eb E0 kk) -> Z.of_nat (length (eb E0 kk)) = n ->
    bv_unsigned (edenot E0 b) + k = off -> usp <= off -> off + n <= TOP ->
    (forall x : word, off <= bv_unsigned x < off + n -> argH0 E0 x = false) ->
    kentry_ok segs E0 Mr0 (KBlob (SA b k) (ELit n) kk).
  Proof.
    intros b k n kk off B Hn Hw Hlo Hhi Hvis. pose proof TOP_hi. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof (u64_range (edenot E0 b)).
    assert (Hst : estart E0 (SA b k) = off) by (unfold estart; cbn [a_base a_off]; lia).
    assert (Hl : elenZ E0 (ELit n) = n) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanSound.APS.elenZ_lit; unfold sp_window_hi in *; lia).
    cbn [kentry_ok]. rewrite Hst, Hl.
    split; [unfold flat; rewrite Hst; unfold sp_window_hi in *; lia|].
    split; [exact Hn|].
    intros i Hi.
    rewrite Mr0_visible; [| rewrite u64_lit; unfold sp_window_hi in *; lia | apply Hvis; rewrite u64_lit; unfold sp_window_hi in *; lia].
    pose proof (full_of_bytes off (eb E0 kk) Hlo ltac:(lia) B (Z.to_nat i) ltac:(lia)) as F.
    rewrite Z2Nat.id in F by lia. exact F.
  Qed.

  Lemma kr_ok : forall e lo hi, lo <= uE E0 e <= hi -> kentry_ok segs E0 Mr0 (KRange e lo hi).
  Proof. intros e lo hi H. cbn [kentry_ok]. unfold uE in H. exact H. Qed.

   
  Lemma Mr0_below : forall a : word, usp - STKW <= bv_unsigned a < usp -> Mr0 a = Some (Z_to_bv 8 0).
  Proof.
    intros a Ha. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof len_av. unfold STKW in Ha.
    rewrite Mr0_visible; [apply FULL0_win; unfold STKW; exact Ha | lia |].
    destruct (argH0 E0 a) eqn:Hb; [|reflexivity]. unfold argH0 in Hb. pose proof SB_lo. pose proof len_ev. pose proof W_range.
    apply orb_prop in Hb as [Hb|Hb]; apply andb_prop in Hb as [Hb _]; apply Z.leb_le in Hb; lia.
  Qed.

  Lemma stack_window_ok :
    kentry_ok segs E0 Mr0 (KWr (SA e_sp0 (- STKW)) (ELit STKW))
    /\ kentry_ok segs E0 Mr0 (KZero (SA e_sp0 (- STKW)) (ELit STKW)).
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi.
    assert (Hst : estart E0 (SA e_sp0 (- STKW)) = usp - STKW).
    { unfold estart. cbn [a_base a_off]. pose proof u_e_sp0 as U. unfold uE in U. rewrite U. lia. }
    assert (Hl : elenZ E0 (ELit STKW) = STKW) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanSound.APS.elenZ_lit; unfold STKW; lia).
    assert (Hfl : flat E0 (SA e_sp0 (- STKW)) (elenZ E0 (ELit STKW))).
    { unfold flat. rewrite Hst, Hl. unfold STKW. lia. }
    split; cbn [kentry_ok]; (split; [exact Hfl|]); rewrite Hst, ?Hl.
    - intros d m Hd Hdm. apply store_ok_of_all; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanSound.APS.u_small by (unfold STKW in *; lia); [unfold STKW in *; lia|].
      intros x Hx. unfold wview. rewrite (Mr0_below x) by lia. discriminate.
    - intros i Hi. apply Mr0_below. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanSound.APS.u_small by (unfold STKW in *; lia). lia.
  Qed.

  

  Lemma not_argH0_low : forall x : word, usp <= bv_unsigned x < usp + 8 * argc + 16 -> argH0 E0 x = false.
  Proof.
    intros x Hx. destruct (argH0 E0 x) eqn:H; [|reflexivity]. unfold argH0 in H. pose proof SB_lo. pose proof len_ev. pose proof W_range.
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H; lia.
  Qed.
  Lemma not_argH0_mid : forall x : word, usp + 8 * argc + 8 * envc + 24 <= bv_unsigned x < SB -> argH0 E0 x = false.
  Proof.
    intros x Hx. destruct (argH0 E0 x) eqn:H; [|reflexivity]. unfold argH0 in H.
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2; lia.
  Qed.

  Lemma argc_word_ok : kentry_ok segs E0 Mr0 (KWord (SA e_sp0 0) 8 (EVar V_ARGC)).
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
    destruct pieces as (P0 & _). pose proof u_e_sp0 as U. unfold uE in U.
    apply (kw_le8 e_sp0 0 (EVar V_ARGC) usp); [exact P0 | lia | lia | unfold L0 in *; lia |].
    intros x Hx. apply not_argH0_low. lia.
  Qed.

  Lemma str_ptrs_hd : forall base (l : list (list byte)), (0 < length l)%nat ->
    nth 0 (map (Z_to_bv 64) (InitMem.str_ptrs base l) ++ [Z_to_bv 64 0]) (Z_to_bv 64 0) = Z_to_bv 64 base.
  Proof. intros base [|s l] H; [cbn in H; lia|]. reflexivity. Qed.
  Lemma str_ptrs_2nd : forall base (l : list (list byte)), (1 < length l)%nat ->
    nth 1 (map (Z_to_bv 64) (InitMem.str_ptrs base l) ++ [Z_to_bv 64 0]) (Z_to_bv 64 0)
    = Z_to_bv 64 (base + Z.of_nat (length (nth 0 l [])) + 1).
  Proof. intros base [|s0 [|s1 l]] H; cbn in H; try lia. reflexivity. Qed.
  Lemma str_ptrs_one : forall base (l : list (list byte)), length l = 1%nat ->
    nth 1 (map (Z_to_bv 64) (InitMem.str_ptrs base l) ++ [Z_to_bv 64 0]) (Z_to_bv 64 0) = Z_to_bv 64 0.
  Proof. intros base [|s0 [|s1 l]] H; cbn in H; try lia. reflexivity. Qed.

  Lemma AP_nth0 : nth 0 (InitMem.argv_ptrs top argv envp execfn ++ [Z_to_bv 64 0]) (Z_to_bv 64 0) = edenot E0 e_str0.
  Proof.
    pose proof u_e_str0 as U. unfold uE in U. pose proof SB_hi. pose proof TOP_hi. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof SB_lo.
    unfold InitMem.argv_ptrs. rewrite (str_ptrs_hd _ _ Hav0).
    change (InitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp)) with SB.
    apply bv_eq. rewrite U. apply u64_lit. pose proof SB_bnd as SBB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. clear - SBB. lia.
  Qed.

  Lemma argv0_word_ok : kentry_ok segs E0 Mr0 (KWord (SA e_sp0 8) 8 e_str0).
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
    destruct pieces as (_ & P1 & _). pose proof u_e_sp0 as U. unfold uE in U.
    assert (Hl : length (InitMem.argv_ptrs top argv envp execfn ++ [Z_to_bv 64 0]) = Datatypes.S (length argv))
      by (rewrite app_length, InitMem.argv_ptrs_length; cbn; lia).
    assert (Hj : (0 < length (InitMem.argv_ptrs top argv envp execfn ++ [Z_to_bv 64 0]))%nat) by (rewrite Hl; lia).
    apply (kw_u64s e_sp0 8 e_str0 (usp + 8) _ 0 P1 Hj AP_nth0).
    - lia.
    - lia.
    - rewrite Hl. unfold argc, L0 in *. lia.
    - intros x Hx. apply not_argH0_low. lia.
  Qed.

   
  Lemma argv1_word_ok : kentry_ok segs E0 Mr0 (kw_argv1 e_argv1w).
  Proof.
    unfold kw_argv1.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range. pose proof TOP_hi.
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    assert (Hw1 : edenot E0 e_argv1w = if (1 <? argc) then edenot E0 e_str1 else Z_to_bv 64 0).
    { unfold e_argv1w. cbn [edenot]. destruct uE0 as (_ & _ & U3 & _). unfold uE in U3. cbn [edenot] in U3.
      apply bv_eq. rewrite u_mul64, u_sltu64, u64_lit, U3 by lia.
      pose proof (u64_range (edenot E0 e_str1)).
      destruct (1 <? argc); [rewrite Z.mul_1_l, Z.mod_small by lia; reflexivity | rewrite u64_lit by lia; reflexivity]. }
    destruct pieces as (_ & P1 & _). pose proof u_e_sp0 as U0. unfold uE in U0.
    assert (Hl : length (InitMem.argv_ptrs top argv envp execfn ++ [Z_to_bv 64 0]) = Datatypes.S (length argv))
      by (rewrite app_length, InitMem.argv_ptrs_length; cbn; lia).
    assert (Hj : (1 < length (InitMem.argv_ptrs top argv envp execfn ++ [Z_to_bv 64 0]))%nat) by (rewrite Hl; unfold argc in *; lia).
    assert (S1 : bv_unsigned (edenot E0 e_sp0) + 16 = usp + 8 + 8 * Z.of_nat 1) by lia.
    assert (S2 : usp <= usp + 8) by lia.
    assert (S3 : usp + 8 + 8 * Z.of_nat (length (InitMem.argv_ptrs top argv envp execfn ++ [Z_to_bv 64 0])) <= TOP)
      by (rewrite Hl; unfold argc, L0 in *; lia).
    assert (S4 : forall x : word, usp + 8 + 8 * Z.of_nat 1 <= bv_unsigned x < usp + 8 + 8 * Z.of_nat 1 + 8 -> argH0 E0 x = false)
      by (intros x Hx; apply not_argH0_low; lia).
    assert (Hc1 : (1 <? argc) = true -> (1 < length argv)%nat) by (intros Hc; apply Z.ltb_lt in Hc; unfold argc in Hc; lia).
    assert (Hc2 : (1 <? argc) = false -> length argv = 1%nat) by (intros Hc; apply Z.ltb_ge in Hc; unfold argc in Hc; pose proof Hav0; lia).
    assert (HN : nth 1 (InitMem.argv_ptrs top argv envp execfn ++ [Z_to_bv 64 0]) (Z_to_bv 64 0) = edenot E0 e_argv1w).
    { rewrite Hw1. clear Hw1. unfold InitMem.argv_ptrs. destruct (1 <? argc) eqn:Hc.
      - rewrite (str_ptrs_2nd _ _ (Hc1 eq_refl)).
        change (InitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp)) with SB.
        apply bv_eq. pose proof u_e_str1 as U. unfold uE in U. rewrite U. fold L0. apply u64_lit.
        pose proof SB_bnd as SBB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. clear - SBB HL0. lia.
      - rewrite (str_ptrs_one _ _ (Hc2 eq_refl)). reflexivity. }
    exact (kw_u64s e_sp0 16 e_argv1w (usp + 8) _ 1 P1 Hj HN S1 S2 S3 S4).
  Qed.

   
  Lemma auxb_eq : split_lit e_auxv = (fst e_auxb, snd e_auxb).
  Proof. unfold e_auxb; destruct (split_lit e_auxv); reflexivity. Qed.
  Lemma auxk_eq : snd e_auxb = 24.
  Proof. vm_compute. reflexivity. Qed.
  Lemma auxb_u : bv_unsigned (edenot E0 (fst e_auxb)) + 24 = usp + 8 * argc + 8 * envc + 24.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev.
    pose proof (split_u E0 e_auxv (fst e_auxb) (snd e_auxb) auxb_eq) as Hs. rewrite u_e_auxv, auxk_eq in Hs.
    apply Hs; lia.
  Qed.

  Let AW := InitMem.auxv_words (launch_auxv inp sp mbase) ph entry0 sp top argv envp execfn uid gid hw.
  Lemma AW_eq : AW = flat_map (fun e : word * word => [fst e; snd e]) AE0.
  Proof. reflexivity. Qed.
  Lemma AE0_length : length AE0 = auxv_count rz.
  Proof. unfold AE0, auxv_entries. cbn [launch_auxv la_rseq]. generalize (kb_rseq (in_kernel inp)); intros []; reflexivity. Qed.

  Lemma aux_bytes : Mem.bytes_at segs FULL0 (usp + 8 * argc + 8 * envc + 24) (Arr.u64s AW).
  Proof.
    destruct pieces as (_ & _ & _ & P3 & _).
    apply (InitMem.bytes_at_eqa segs FULL0 _ _ _ P3). unfold InitMem.auxv_addr, InitMem.argc, InitMem.envc, usp, argc, envc. lia.
  Qed.

  Lemma AW_len : length AW = (2 * length AE0)%nat.
  Proof. rewrite AW_eq. apply flat_pairs_length. Qed.

   
  Lemma aux_end : usp + 8 * argc + 8 * envc + 24 + 16 * Z.of_nat (length AE0) <= InitMem.rnd_addr rz sp argv envp.
  Proof.
    rewrite AE0_length, rnd_eq. unfold auxv_count, W, rbit.
    pose proof (Z.mod_pos_bound (argc + envc + 3) 2 ltac:(lia)). generalize (kb_rseq (in_kernel inp)); intros []; cbn [Z.of_nat Pos.of_succ_nat]; lia.
  Qed.

  Lemma aux_word_ok : forall (j : nat) v,
    (j < 2 * length AE0)%nat ->
    nth j AW (Z_to_bv 64 0) = edenot E0 v ->
    kentry_ok segs E0 Mr0 (KWord (SA (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j)) 8 v).
  Proof.
    intros j v Hj Hv. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
    pose proof aux_end as AEn. pose proof rnd_eq as RE. pose proof AW_len as Hlw. pose proof auxb_u as AU.
    assert (Hj' : (j < length AW)%nat) by lia.
    apply (kw_u64s (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j) v (usp + 8 * argc + 8 * envc + 24) AW j aux_bytes Hj' Hv).
    - rewrite auxk_eq. lia.
    - lia.
    - rewrite Hlw. rewrite Nat2Z.inj_mul. unfold L0 in *. lia.
    - intros x Hx. apply not_argH0_mid. lia.
  Qed.

  Lemma auxw_ok : forall (i : nat) ty v,
    (i < length AE0)%nat ->
    fst (nth i AE0 (Z_to_bv 64 0, Z_to_bv 64 0)) = Z_to_bv 64 ty ->
    snd (nth i AE0 (Z_to_bv 64 0, Z_to_bv 64 0)) = edenot E0 v ->
    know_ok segs E0 Mr0 (auxw (Z.of_nat i) ty v).
  Proof.
    intros i ty v Hi H1 H2. unfold auxw. destruct (flat_pairs_nth AE0 i Hi) as [N1 N2].
    constructor; [|constructor; [|constructor]].
    - replace (snd e_auxb + 16 * Z.of_nat i) with (snd e_auxb + 8 * Z.of_nat (2 * i)) by lia.
      apply aux_word_ok; [lia|]. rewrite AW_eq, N1, H1. reflexivity.
    - replace (snd e_auxb + 16 * Z.of_nat i + 8) with (snd e_auxb + 8 * Z.of_nat (2 * i + 1)) by lia.
      apply aux_word_ok; [lia|]. rewrite AW_eq, N2, H2. reflexivity.
  Qed.

  Lemma auxk_ok : forall (i : nat) ty kk,
    (i < length AE0)%nat ->
    fst (nth i AE0 (Z_to_bv 64 0, Z_to_bv 64 0)) = Z_to_bv 64 ty ->
    eb E0 kk = word_to_le_bytes 8 (snd (nth i AE0 (Z_to_bv 64 0, Z_to_bv 64 0))) ->
    know_ok segs E0 Mr0 (auxk (Z.of_nat i) ty kk).
  Proof.
    intros i ty kk Hi H1 H2. unfold auxk. destruct (flat_pairs_nth AE0 i Hi) as [N1 N2].
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
    pose proof aux_end as AEn. pose proof rnd_eq as RE. pose proof AW_len as Hlw. pose proof auxb_u as AU.
    constructor; [|constructor; [|constructor]].
    - replace (snd e_auxb + 16 * Z.of_nat i) with (snd e_auxb + 8 * Z.of_nat (2 * i)) by lia.
      apply aux_word_ok; [lia|]. rewrite AW_eq, N1, H1. reflexivity.
    - pose proof (InitMem.bytes_at_slice segs FULL0 _ _ (8 * (2 * i + 1)) 8 aux_bytes ltac:(rewrite Arr.u64s_length; lia)) as S.
      rewrite (u64s_slice AW (2 * i + 1) ltac:(lia)) in S. rewrite AW_eq, N2 in S.
      assert (Hb : Mem.bytes_at segs FULL0 (usp + 8 * argc + 8 * envc + 24 + Z.of_nat (8 * (2 * i + 1))) (eb E0 kk))
        by (rewrite H2; exact S).
      apply (kb_at (fst e_auxb) (snd e_auxb + 16 * Z.of_nat i + 8) 8 kk _ Hb).
      + rewrite H2. reflexivity.
      + rewrite auxk_eq. lia.
      + lia.
      + unfold L0 in *. lia.
      + intros x Hx. apply not_argH0_mid. lia.
  Qed.

   
  Lemma atrb_eq : split_lit e_atrandom = (fst e_atrb, snd e_atrb).
  Proof. unfold e_atrb; destruct (split_lit e_atrandom); reflexivity. Qed.

  Lemma atr_estart : estart E0 (SA (fst e_atrb) (snd e_atrb)) = InitMem.rnd_addr rz sp argv envp.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    pose proof (split_u E0 e_atrandom (fst e_atrb) (snd e_atrb) atrb_eq) as Hs. rewrite u_e_atrandom in Hs.
    assert (Hak : 0 <= snd e_atrb <= 456) by (vm_compute; split; discriminate).
    rewrite rnd_eq in Hs. specialize (Hs ltac:(lia) ltac:(lia)).
    unfold estart; cbn [a_base a_off]. rewrite rnd_eq. lia.
  Qed.

  Lemma atrandom_ok : kentry_ok segs E0 Mr0 (KBlob (SA (fst e_atrb) (snd e_atrb)) (ELit 16) K_RND).
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
    pose proof atr_estart as AS. unfold estart in AS. cbn [a_base a_off] in AS. rewrite rnd_eq in AS.
    destruct pieces as (_ & _ & _ & _ & P4 & _). rewrite rnd_eq in P4.
    apply (kb_at (fst e_atrb) (snd e_atrb) 16 K_RND (usp + 8 * argc + 8 * envc + 456 + 8 * W));
      [exact P4 | change (eb E0 K_RND) with (at_random_bytes (ed_random draw)); rewrite length_at_random_bytes; reflexivity
      | exact AS | lia | unfold L0 in *; lia |].
    intros x Hx. apply not_argH0_mid. lia.
  Qed.

   
  Lemma rnd_wrap : forall i, 0 <= i < 16 ->
    FULL0 (Z_to_bv 64 (InitMem.rnd_addr rz sp argv envp + i))
    = Some (nth (Z.to_nat i) (at_random_bytes (ed_random draw)) (Z_to_bv 8 0)).
  Proof.
    intros i Hi. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof SB_lo. pose proof SB_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    destruct pieces as (_ & _ & _ & _ & P4 & _).
    pose proof (full_of_bytes (InitMem.rnd_addr (kb_rseq (in_kernel inp)) sp (in_argv inp) (in_envp inp)) (at_random_bytes (ed_random draw))
                  ltac:(rewrite rnd_eq; lia) ltac:(rewrite rnd_eq, length_at_random_bytes; unfold L0 in *; lia) P4 (Z.to_nat i)
                  ltac:(rewrite length_at_random_bytes; lia)) as F.
    rewrite Z2Nat.id in F by lia. exact F.
  Qed.

  Lemma kimg_ok : kentry_ok segs E0 Mr0 (KImg (img_lo A) (img_hi A)).
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof (if_hull _ _ _ IMG) as (H1 & H2 & H3 & H4). cbn [kentry_ok]. split; [lia|]. split; [lia|]. intros i Hi.
    unfold Mr0, Mr, mrestrict. destruct (hid A argH0 E0 cs0 model0 (Z_to_bv 64 i)); [reflexivity|].
    apply FULL0_low. rewrite u64_lit; lia.
  Qed.

  Lemma rw_window_ok : kentry_ok segs E0 Mr0 (KWr (SA (ELit 0) (rw_lo A)) (ELit (rw_len A))).
  Proof.
    pose proof (if_rw _ _ _ IMG) as ((R1 & R0' & R2) & R3).
    assert (Hst : estart E0 (SA (ELit 0) (rw_lo A)) = rw_lo A) by (unfold estart; cbn [a_base a_off]; rewrite edenot_lit, u64_lit; lia).
    assert (Hl : elenZ E0 (ELit (rw_len A)) = rw_len A) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanSound.APS.elenZ_lit; lia).
    cbn [kentry_ok]. rewrite Hst, Hl. split; [unfold flat; rewrite Hst; lia|].
    intros d m Hd Hdm. destruct m as [|m']; [reflexivity|].
    assert (Hu : bv_unsigned (Z_to_bv 64 (rw_lo A + d)) = rw_lo A + d) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanSound.APS.u_small; rewrite Nat2Z.inj_succ in Hdm; lia).
    apply store_ok_of_all; rewrite Hu; [lia|].
    intros x Hx. apply R3. lia.
  Qed.

  Lemma atr_ptr_eq : Z_to_bv 64 (InitMem.rnd_addr rz sp argv envp) = edenot E0 e_atrandom.
  Proof. apply bv_eq. pose proof u_e_atrandom as U. unfold uE in U. rewrite U. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi.
    pose proof len_av. pose proof len_ev. pose proof W_range. rewrite rnd_eq in *. apply u64_lit. unfold sp_window_hi, L0 in *. lia. Qed.

  Lemma eb0_ax : forall i, (i < length AE0)%nat ->
    eb E0 (K_AX i) = word_to_le_bytes 8 (snd (nth i AE0 (Z_to_bv 64 0, Z_to_bv 64 0))).
  Proof.
    intros i Hi. cbn [eb E0]. unfold blobs0, K_AX, K_RND, K_STR, K_GID.
    replace (Nat.eqb (28 + i) 25) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.eqb (28 + i) 26) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.eqb (28 + i) 27) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.leb 28 (28 + i)) with true by (symmetry; apply Nat.leb_le; lia).
    replace (28 + i - 28)%nat with i by lia. reflexivity.
  Qed.
  Lemma eb0_gid : eb E0 K_GID = word_to_le_bytes 8 gid.
  Proof. reflexivity. Qed.

  Lemma init_kn_with_ok : forall atr, kentry_ok segs E0 Mr0 atr -> know_ok segs E0 Mr0 (init_kn_with rz atr A).
  Proof.
    intros atr Hatr.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof W_range.
    pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi.
    pose proof brk_range as [B1 B2]. pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4).
    pose proof (if_ph _ _ _ IMG) as (P1 & P2 & P3).
    destruct uE0 as (U1 & U2 & U3 & U4 & U5 & U6 & U7).
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    assert (AL : (26 < length AE0)%nat) by (rewrite AE0_length; unfold auxv_count; generalize (kb_rseq (in_kernel inp)); intros []; lia).
    unfold init_kn_with.
    destruct stack_window_ok as [SW1 SW2].
    apply Forall_app; split.
    { apply Forall_cons; [apply kr_ok; rewrite U1; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U2; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_sp; lia|].    
      apply Forall_cons; [apply kr_ok; unfold eaddz, uE; rewrite mkAlu_denot, edenot_lit, u_add64, u64_lit by lia;
                          pose proof u_e_atrandom as U; unfold uE in U; rewrite U, rnd_eq; rewrite Z.mod_small by (unfold sp_window_hi in *; lia);
                          unfold sp_window_hi in *; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_atr8; unfold sp_window_hi in *; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_sp0; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_pd; lia|].    
      apply Forall_cons; [apply kr_ok; rewrite u_sp8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U3; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U4; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U5; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_L1; pose proof L1_range; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_uid; unfold valid_id in Huid; pose proof (u64_range uid); lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_hw; pose proof hw_range; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U6; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U7; unfold BRK_ASLR in *; clear - B1 B2 I1 I2 I3 I4; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_str0; unfold STR_LO, STR_HI, sp_window_hi in *; lia|].
      apply Forall_cons; [exact SW1|].
      apply Forall_cons; [exact SW2|].
      apply Forall_cons; [exact argc_word_ok|].
      apply Forall_cons; [exact argv0_word_ok|].
      apply Forall_cons; [exact argv1_word_ok|].
      apply Forall_nil. }
    apply Forall_app; split.
    { unfold auxv_kn.
      repeat (apply Forall_app; split).
      all: first
        [ apply (auxk_ok 0 33 (K_AX 0)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 1 40 (K_AX 1)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 2 41 (K_AX 2)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 3 42 (K_AX 3)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 4 43 (K_AX 4)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 5 44 (K_AX 5)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 6 45 (K_AX 6)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 7 46 (K_AX 7)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 8 47 (K_AX 8)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxk_ok 9 51 (K_AX 9)); [lia | reflexivity | apply eb0_ax; lia]
        | apply (auxw_ok 10 16 (EVar V_HW)); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 11 6 (ELit 4096)); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 12 17 (ELit 100)); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 13 3 (ELit (ph_addr_z A))); [lia | reflexivity | cbn [edenot]; rewrite P1; reflexivity]
        | apply (auxw_ok 14 4 (ELit (ph_ent_z A))); [lia | reflexivity | cbn [edenot]; rewrite P2; reflexivity]
        | apply (auxw_ok 15 5 (ELit (ph_num_z A))); [lia | reflexivity | cbn [edenot]; rewrite P3; reflexivity]
        | apply (auxw_ok 16 7 (ELit 0)); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 17 8 (ELit 0)); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 18 9 (ELit (a_entry A))); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 19 11 (EVar V_UID)); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 20 12 (EVar V_UID)); [lia | reflexivity | reflexivity]
        | apply (auxk_ok 21 13 K_GID); [lia | reflexivity | reflexivity]
        | apply (auxk_ok 22 14 K_GID); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 23 23 (ELit 0)); [lia | reflexivity | reflexivity]
        | apply (auxw_ok 24 25 e_atrandom); [lia | reflexivity | exact atr_ptr_eq]
        | apply (auxk_ok 25 31 (K_AX 25)); [lia | reflexivity | apply eb0_ax; lia]
        | idtac ].
      case_eq (kb_rseq (in_kernel inp)); intros Er; repeat (apply Forall_app; split).
      all: first [ apply (auxw_ok 26 27 (ELit 28)) | apply (auxw_ok 27 28 (ELit 32)) | apply (auxw_ok 28 0 (ELit 0))
                 | apply (auxw_ok 26 0 (ELit 0)) ].
      all: try (rewrite AE0_length; unfold auxv_count; rewrite Er; lia).
      all: unfold AE0, auxv_entries; cbn [launch_auxv la_rseq]; rewrite Er; reflexivity. }
    apply Forall_cons; [exact Hatr|].
    apply Forall_cons; [exact kimg_ok|].
    apply Forall_cons; [exact rw_window_ok|].
    apply Forall_nil.
  Qed.

  Lemma init_kn_ok : know_ok segs E0 Mr0 (init_kn rz A).
  Proof. exact (init_kn_with_ok _ atrandom_ok). Qed.

   
   
   

  Lemma init_regs_nth : forall n, nth n init_regs (ELit 0) = if Nat.eqb n 2 then e_sp0 else ELit 0.
  Proof.
    intros n. unfold init_regs.
    do 32 (destruct n as [|n]; [reflexivity|]). cbn. destruct n; reflexivity.
  Qed.

  Lemma init_regs_ok : regs_ok E0 init_regs R0.
  Proof.
    intros r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
    - assert (r = 0%bv) by (apply bv_eq; unfold bv_eqb in Hr0; lia). subst r. reflexivity.
    - rewrite init_regs_nth. pose proof (ridx_range r) as Hlt.
      destruct (Nat.eqb (ridx r) 2) eqn:H2.
      + apply Nat.eqb_eq in H2. rewrite edenot_e_sp0.
        assert (r = 2%bv) by (rewrite <- (ridx_roundtrip r); rewrite H2; apply bv_eq; reflexivity). subst r. reflexivity.
      + rewrite edenot_lit. apply Nat.eqb_neq in H2.
        rewrite <- (ridx_roundtrip r). rewrite <- (ridx_roundtrip r) in Hr0.
        set (n := ridx r) in *. clearbody n.
        do 32 (destruct n as [|n]; [first [exfalso; lia | vm_compute in Hr0 |- *; first [discriminate | reflexivity]] |]).
        exfalso. lia.
  Qed.

   
  Let pdu := usp - usp mod 4096.
  Lemma u_stkwin : uE E0 (eaddz e_pd STK_OFF) = pdu - 8388608.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof u_e_pd as U.
    unfold eaddz, uE in *. rewrite mkAlu_denot, edenot_lit, u_add64, U. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (bv_modulus 64) with (2^64)%Z. unfold STK_OFF, pdu. rewrite Zplus_mod_idemp_r, Z.mod_small by lia. lia.
  Qed.
  Lemma u_stkwlen : uE E0 e_stkwlen = STK_WTOP - pdu.
  Proof.
    pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. pose proof u_e_pd as U.
    unfold e_stkwlen, esub, uE in *. rewrite mkAlu_denot, edenot_lit, u_sub64, U. unfold STK_WTOP, STK_OFF, pdu.
    rewrite u64_lit by lia. rewrite Z.mod_small by lia. lia.
  Qed.

  Lemma allowA_init : allowA A E0 cs0 =
    [(pagedown (img_lo A), pageup (img_lo A + (img_hi A - img_lo A)));
     (pagedown (shadow_off A + img_lo A / 8), pageup (shadow_off A + (img_lo A + (img_hi A - img_lo A)) / 8));
     (pagedown (pdu - 8388608), pageup (pdu - 8388608 + (STK_WTOP - pdu)));
     (pagedown (shadow_off A + (pdu - 8388608) / 8), pageup (shadow_off A + (pdu - 8388608 + (STK_WTOP - pdu)) / 8))].
  Proof.
    pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4).
    unfold allowA, cs0, init_acs_of, init_acs_of_with, init_vis. cbn [a_vis a_ghost app flat_map allow1 fst snd].
    unfold sh_lo, sh_hi. cbn [fst snd]. rewrite u_stkwin, u_stkwlen.
    unfold uE. rewrite !edenot_lit, !u64_lit by lia. reflexivity.
  Qed.

  Lemma abytes_init : A_bytes (allowA A E0 cs0) <= vis_cost (img_hi A - img_lo A) + vis_cost STK_WMAX
                      /\ vis_cost (img_hi A - img_lo A) + vis_cost STK_WMAX <= LIMIT.
  Proof.
    pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4). pose proof (if_shadow _ _ _ IMG) as S1. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi.
    rewrite allowA_init. cbn [A_bytes fst snd].
    replace (img_lo A + (img_hi A - img_lo A)) with (img_hi A) by lia.
    replace (pdu - 8388608 + (STK_WTOP - pdu)) with (STK_WTOP - 8388608) by lia.
    assert (Hpdu : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR <= pdu <= usp /\ pdu mod 4096 = 0) by (unfold pdu, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR; lia).
    unfold vis_cost, STK_WMAX, STK_WTOP, STK_OFF, LIMIT, source_alloc_limit in *.
    assert (P1 : forall z, z mod 4096 = 0 -> pagedown z = z) by (intros z Hz; unfold pagedown; lia).
    assert (P2 : forall z, z mod 4096 = 0 -> pageup z = z) by (intros z Hz; unfold pageup; lia).
    rewrite (P1 (img_lo A) I3), (P2 (img_hi A) I4).
    pose proof (pageup_minus_pagedown (shadow_off A + img_lo A / 8) (shadow_off A + img_hi A / 8) ltac:(lia)).
    pose proof (pageup_minus_pagedown (pdu - 8388608) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.TWO47 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STK_OFF - 8388608) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.TWO47, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STK_OFF; lia)).
    pose proof (pageup_minus_pagedown (shadow_off A + (pdu - 8388608) / 8) (shadow_off A + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.TWO47 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STK_OFF - 8388608) / 8) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.TWO47, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STK_OFF; lia)).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.TWO47, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STK_OFF in *. split; lia.
  Qed.

   
  Theorem init_cs_ok : cs_ok segs A LIMIT SINV0 argH0 (APS.mkLaunchFs (mkFsState (in_fs inp) (in_cwd inp)) (in_channel_reader inp)) E0 cs0 R0 FULL0 model0.
  Proof.
    destruct model0_facts as (M1 & M2 & M3 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13 & M14).
    destruct model0_res as (rx & RX1 & RX2 & RX3 & RX4 & RX5).
    pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4). pose proof brk_range as [B1 B2]. pose proof (u64_range brk0) as [B3 B4].
    destruct abytes_init as [AB1 AB2].
    constructor; cbn [cs0 init_acs_of init_acs_of_with a_ss s_regs s_log kn s_know a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset];
      rewrite ?M1, ?M2, ?M3, ?M5, ?M6, ?M7, ?M8, ?M9, ?M10, ?M11, ?M12, ?M13, ?M14.
    - exact init_regs_ok.
    - reflexivity.
    - exact init_kn_ok.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    -   reflexivity.
    -   reflexivity.
    - first [reflexivity | intros _; reflexivity].
    - exists rx. split; [exact RX1|]. split; [exact RX2|]. split; [exact RX3|]. exact RX4.
    - exact Hlim.    
    - reflexivity.
    - constructor.    
    - apply seps_nil.
    - unfold model_ivs_wf. rewrite M5, M6, M7. repeat split; try (intros q []).
      unfold model0. apply init_sp_ok_init_model. exact Hsp.   
    - constructor.
    - constructor.
    -   rewrite u_e_sp0. reflexivity.
    -   rewrite u_e_sp0. pose proof usp_lo. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in *. pose proof usp_hi. unfold CEIL, TOPMAX. lia.
    - intros z Hz. exact Hz.
    - constructor.
    - constructor.
    - rewrite app_nil_r, RX1, sum_sizes_app, (if_sizes _ _ _ IMG). lia.
    - unfold escale. rewrite mkMd_denot. cbn [edenot]. apply bv_eq. rewrite u_mul64, u64_lit by lia.
      destruct uE0 as (_ & _ & _ & _ & _ & _ & U7). unfold uE in U7. cbn [edenot] in U7. rewrite U7.
      rewrite Z.mod_small by lia. lia.
    - lia.
    - lia.
    - exact AB1.
    - constructor; rewrite ?M8, ?M9, ?M13; [constructor | intros p [] | intros p [] | intros p [] | lia].
    - intros a _ Hm. exact (eq_sym Hm) || discriminate Hm.
    - split; [intros; reflexivity | split; [intros; reflexivity | reflexivity]].
    - constructor.    
    - intros z Hz. exact Hz.    
    - constructor.    
    - constructor.    
    - constructor.    
    - exact RX5.      
    -  
      rewrite ?M12. destruct Hmb as (MB1 & _). unfold MBASE_MIN. unfold mmap_base_min in MB1. lia.
  Qed.

   
  Theorem init_cfg_eq : forall apc : N, Z.of_N apc = a_entry A ->
    init_config segs apc ph sp brk0 mbase draw lim inp = cfg_of segs R0 (a_entry A) FULL0 model0.
  Proof.
    intros apc Hpc. unfold init_config, cfg_of. rewrite init_mkst. rewrite Hpc. reflexivity.
  Qed.
End Init.
