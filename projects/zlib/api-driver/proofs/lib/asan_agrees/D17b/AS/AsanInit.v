(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(*            (               )             PORTED to the launch block of lps          (StackLayout.build_stack_bytes:
   the strings at the stack top, 27 or 29 auxv entries by CONFIG_RSEQ, the zero window from
   Run.stack_window_lo). The Section now takes the run's ProcInput [inp] and EntryDraw [draw] with the launch
   hypotheses of D17b/DP/Startup.v; the block is read through Lib/InitMem (geom_of_launch, img_pieces). The start
   state is AsanPlanCore's init_acs_of (kb_rseq (in_kernel inp)) A; cs_ok carries           's fields (co_res,
   co_totsz, co_mres, co_vdso) from AsanResxInit.resx_init. *)

(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StreamSim StepTac ShapeAlgU2 AgentLib StartupAux RefLayout ArgvEnv AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AsanCeil.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanResxInit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem Mem Arr.
(* [comment removed for export] *)
From Stdlib Require Import Zify.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_AsanInit () := KReplay.lz_vm "##aAC:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b2AS8AsanInit7if_hullI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C;!toaPlan2AP6img_lo!stohi!uL<3pow!uM@2!sD=8positive!sKI3!w<82eq00I!tP?!wY=6moduloC9!vIT!vD'Acct7A_bytes!w8^=!w8'Sound3APS6allowA!x4cInit!vK$2E!u}=3add!yEj8vis_cost!t;=sub!t;kSTK_WMAX!~9g5LIMIT!spg9if_shadow!u^j:!st%_off!|6G1!yKl6usp!#3Qe!sv1hiC!}~78eq_ind_r!~D29Datatypes4list!~J/!sF3prod00K!sfA2K!sfA1!}}p8pagedown!~{qpageup!|r=div!|rpTOP!vuB1K!#7C:1C4ELinuxProcessSemantics?!s<23Run?stack_window_lo!sbK5State9in_kernel!v9=mul!yX=bool00!tCQ7kb_rseq!#9<U3Lib7InitMem8str_base!tLK;StackLayout6ed_top!u/Rin_argv!s\Uenvp!w`Uexecfn!#<{<of_natC!wc;6lengthI45stdpp9bitvector;definitions2bv!~`/!#>L3N02!t/,5Lists7ListDef3nth!{K<3na!#3A>!sE$1C!ti@;bv_unsigned!u{34Znat5Nat2Z9is_nonneg!vH<>pow_po!sND2lt!#Ai74True!#AM=:pow!t&'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&I!sW5:ZM!s1';!t8%!|+$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula04!sh6=Ring!uA+7!sQ'0C!su;5eKind!#3t<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!st13Op2!spG3!sIE4K!uqA1!vX<8B!uJ&C!ye@CZ!sT$Checker_soundK!#8'@1!sxA=!sx0C!y]<4find!#@V76!#@V$!v<E1!}6<7div_mo!t-93no!#H'<=mod!~x$bound!sMAneg!sM25!tu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#3v<1!#;gY9LiaTuning9zify_done!|b<:comparison!#57=7!sL%eK!xz@!#4[/3!|GD5Psatz06!sOK4!y9>3Pol!#B1-!#R45!t_L2!u\N!sRO1!#6EE8!sJF7!}h<6option!td8!|[25!t7F5!#5RH3!sMI!t@G!#WX85False!#9-7!#<J/div!#<J0!x`K5!sOK7!#K\oE!#K\$_minus_!#Lg&!x&E7!#3;73and!#R%m;!#YF$_init".
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.
(* [comment removed for export] *)
Local Ltac Stdlib.micromega.Lia.lia ::=
  first [ intros; Zify.zify_pre_hook; zify_elim_let; zify_op; (Zify.zify_iter_specs); Zify.zify_saturate; Zify.zify_post_hook; xlia zchecker
        | Zify.zify; xlia zchecker ].

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Local Notation uE := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE.

(* [comment removed for export] *)
Definition LIMIT : Z := source_alloc_limit.

(* [comment removed for export] *)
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

(*             list facts the block readers use *)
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
  (* the AT_RANDOM offset word: the odd-item gap (in words) plus 4 per CONFIG_RSEQ pair *)
  Let W := (argc + envc + 3) mod 2 + 4 * rbit.
  Definition AE0 : list (word * word) :=
    auxv_entries (launch_auxv inp sp mbase) ph entry0 uid gid hw
      (Z_to_bv 64 (InitMem.rnd_addr rz sp argv envp)) (Z_to_bv 64 (InitMem.xfn_base top argv envp execfn)).

  Definition vals0 : list word :=
    [Z_to_bv 64 (usp / 32768); Z_to_bv 64 argc; Z_to_bv 64 envc; Z_to_bv 64 L0; Z_to_bv 64 W;
     Z_to_bv 64 (bv_unsigned brk0 / 4096); Z_to_bv 64 ((usp mod 4096) / 16); Z_to_bv 64 L1; uid; hw;
     Z_to_bv 64 ((usp mod 32768) / 4096)].   (* [comment removed for export] *)
  (* the blobs: AT_RANDOM's bytes, the string base, the gid, and the value word of auxv entry i at K_AX i *)
  Definition blobs0 (k : nat) : list byte :=
    if Nat.eqb k K_RND then at_random_bytes (ed_random draw)
    else if Nat.eqb k K_STR then word_to_le_bytes 8 (Z_to_bv 64 SB)
    else if Nat.eqb k K_GID then word_to_le_bytes 8 gid
    else if Nat.leb 28 k then word_to_le_bytes 8 (snd (nth (k - 28) AE0 (Z_to_bv 64 0, Z_to_bv 64 0)))
    else [].
  Definition E0 : env := Env (fun n => nth n vals0 (Z_to_bv 64 0)) blobs0.

  (* the hidden bytes: the envp array with its NULL, and the strings at the stack top *)
  Definition argH0 (E : env) (a : word) : bool :=
    let z := bv_unsigned a in
    (((usp + 8 * argc + 16 <=? z) && (z <? usp + 8 * argc + 8 * envc + 24))
     || ((SB <=? z) && (z <? TOP)))%bool.

  Definition SINV0 (E : env) (M : word -> option byte) : Prop :=
    (forall n, (n < NX0)%nat -> ev E n = ev E0 n)
    /\ (forall a, argH0 E a = true -> M a = FULL0 a)
    /\ eb E = eb E0.

  (* [comment removed for export] *)
  Lemma Hlo' : (sp_window_lo <= bv_unsigned sp)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hhi' : (bv_unsigned sp <= sp_window_hi)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hal' : (bv_unsigned sp mod 16 = 0)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hav0 : (0 < length argv)%nat. Proof. destruct Hva as [[? ?] _]; lia. Qed.

  Lemma len_av : 1 <= argc <= 1024.
  Proof. unfold argc. destruct Hva as [H _]. lia. Qed.
  Lemma len_ev : 0 <= envc <= 256.
  Proof. unfold envc. destruct Hve as [H _]. lia. Qed.
  Lemma usp_lo : 0x7fff80000000 <= usp.
  Proof. unfold usp. destruct Hsp as [H _]. exact H. Qed.
  Lemma usp_al : usp mod 16 = 0.
  Proof. unfold usp. destruct Hsp as (_ & _ & H). exact H. Qed.

  (* ---------- the block's geometry (Lib/InitMem) ---------- *)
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

  Lemma SB_bnd : 0x7fff80000000 <= SB /\ SB + L0 + 10 <= 2 ^ 47.
  Proof.
    pose proof SB_lo as A1. pose proof SB_hi as A2. pose proof TOP_hi as A3. pose proof usp_lo as A4.
    pose proof len_av as A5. pose proof len_ev as A6. pose proof W_range as A7. unfold sp_window_hi in A3.
    clearbody SB TOP W. clear - A1 A2 A3 A4 A5 A6 A7. lia.
  Qed.

  Lemma usp_hi : usp + 480 <= 2 ^ 47.
  Proof. pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi. pose proof len_av. pose proof len_ev. pose proof W_range. unfold sp_window_hi in *. unfold L0 in *. lia. Qed.

  Lemma usp_fit : usp + Z.of_nat (length img) <= 2 ^ 47.
  Proof. rewrite img_len. pose proof TOP_hi. unfold sp_window_hi in *. lia. Qed.

  Lemma rnd_eq : InitMem.rnd_addr rz sp argv envp = usp + 8 * argc + 8 * envc + 456 + 8 * W.
  Proof. unfold InitMem.rnd_addr. rewrite head_eq. unfold usp. lia. Qed.

  (* [comment removed for export] *)
  Lemma brk_range : img_hi A <= bv_unsigned brk0 <= img_hi A + BRK_ASLR /\ bv_unsigned brk0 mod 4096 = 0.
  Proof.
    destruct Hbrk as (H1 & H2 & H3). unfold brk_aslr_max in H2. unfold page_size in H3.
    rewrite (if_top _ _ _ IMG) in H1, H2. unfold BRK_ASLR. lia.
  Qed.

  (* ---------- the env ---------- *)
  Lemma uE0 :
    uE E0 (EVar V_S1) = usp / 32768 /\ uE E0 (EVar V_S2) = (usp mod 4096) / 16
    /\ uE E0 (EVar V_ARGC) = argc /\ uE E0 (EVar V_ENVC) = envc /\ uE E0 (EVar V_L0) = L0
    /\ uE E0 (EVar V_W) = W /\ uE E0 (EVar V_BRK) = bv_unsigned brk0 / 4096.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    pose proof (u64_range brk0) as [B1 B2].
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva ltac:(destruct Hva as [Hl _]; lia)). lia. }
    unfold uE. cbn [edenot E0 ev nth vals0 V_S1 V_S2 V_ARGC V_ENVC V_L0 V_W V_BRK].
    rewrite !u64_lit by lia. repeat split; reflexivity.
  Qed.
  (* [comment removed for export] *)
  Lemma uE0_sp : uE E0 (EVar V_SP) = (usp mod 32768) / 4096.
  Proof.
    pose proof usp_lo. pose proof usp_hi. unfold uE. cbn [edenot E0 ev nth vals0 V_SP]. rewrite u64_lit by lia. reflexivity.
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
    pose proof usp_lo. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & U2 & _). pose proof uE0_sp as U9.
    unfold e_sp0, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U2, U9.
    clear - H H0 H1. rewrite !Z.mod_small by lia. lia.
  Qed.
  (* [comment removed for export] *)
  Lemma u_e_pd : uE E0 e_pd = usp - usp mod 4096.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & _). pose proof uE0_sp as U9.
    unfold e_pd, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U9.
    clear - H H0 H1. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma edenot_e_sp0 : edenot E0 e_sp0 = sp.
  Proof. apply bv_eq. exact u_e_sp0. Qed.

  (* [comment removed for export] *)
  Lemma argH0_high : forall E a, argH0 E a = true -> CEIL <= bv_unsigned a.
  Proof.
    intros E a H. unfold argH0 in H. pose proof usp_lo. pose proof SB_lo. pose proof len_av. pose proof len_ev. pose proof W_range.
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

  (* [comment removed for export] *)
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
    pose proof usp_lo. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & U2 & _). pose proof uE0_sp as U9.
    unfold eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U2, U9.
    clear - H H0 H1. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_envp : uE E0 e_envp = usp + 8 * argc + 16.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. destruct uE0 as (_ & _ & U3 & _).
    pose proof u_e_sp0 as US. unfold e_envp, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite US, U3.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_auxv : uE E0 e_auxv = usp + 8 * argc + 8 * envc + 24.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. destruct uE0 as (_ & _ & _ & U4 & _).
    pose proof u_e_envp as UE. unfold e_auxv, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite UE, U4.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma eb0_str : eb E0 K_STR = word_to_le_bytes 8 (Z_to_bv 64 SB).
  Proof. reflexivity. Qed.

  Lemma u_e_str0 : uE E0 e_str0 = SB.
  Proof.
    pose proof usp_lo. pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    unfold e_str0, uE. cbn [edenot]. unfold blob_val, blob_bytes. cbv beta iota zeta. rewrite eb0_str.
    rewrite (slice_word_bytes 8 (Z.to_nat 0) 8 (Z_to_bv 64 SB)) by lia.
    change (2 ^ (8 * Z.of_nat (Z.to_nat 0))) with 1. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Z.div_1_r.
    rewrite (u64_lit SB) by (unfold sp_window_hi, L0 in *; lia). rewrite (Z.mod_small SB) by (unfold sp_window_hi, L0 in *; lia).
    apply u64_lit. unfold sp_window_hi, L0 in *; lia.
  Qed.

  Lemma u_e_str1 : uE E0 e_str1 = SB + L0 + 1.
  Proof.
    pose proof usp_lo. pose proof SB_hi. pose proof TOP_hi. pose proof SB_lo.
    destruct uE0 as (_ & _ & _ & _ & U5 & _).
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    pose proof u_e_str0 as US. unfold e_str1, eadd, eaddz, uE in *. rewrite !mkAlu_denot, !edenot_lit.
    rewrite !u_add64.
    rewrite (u64_lit 1) by lia.
    rewrite US, U5.
    pose proof SB_bnd as SBB.
    rewrite (Z.mod_small (L0 + 1)) by lia.
    rewrite (Z.mod_small (SB + (L0 + 1))) by (clear - SBB HL0; lia).
    lia.
  Qed.

  Lemma u_e_atrandom : uE E0 e_atrandom = InitMem.rnd_addr rz sp argv envp.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    destruct uE0 as (_ & _ & _ & _ & _ & U6 & _). rewrite rnd_eq.
    pose proof u_e_auxv as UA. unfold e_atrandom, eadd, eaddz, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by (unfold sp_window_hi, L0 in *; lia). rewrite UA, U6.
    rewrite !Z.mod_small by (unfold sp_window_hi, L0 in *; lia). lia.
  Qed.

  Lemma u_e_atr8 : uE E0 e_atr8 = usp / 8 + argc + envc + W.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    destruct uE0 as (U1 & U2 & U3 & U4 & U5 & U6 & U7). pose proof u_sp8 as U8.
    unfold e_atr8, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia.
    rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit, !u_add64, !u_mul64, !u64_lit in U8 by lia.
    rewrite U1, U2, U3, U4, U6 in *.
    (* [comment removed for export] *)
    rewrite U8. clear U8 U1 U2 U5 U7.
    rewrite (Z.mod_small (envc + W)) by lia. rewrite (Z.mod_small (argc + (envc + W))) by lia. rewrite Z.mod_small by lia. lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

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
    pose proof usp_lo. pose proof usp_hi. destruct Hmb as (M1 & M2 & M3).
    assert (HA : MBASE_MIN <= bv_unsigned mbase) by (unfold MBASE_MIN, mmap_base_min in *; lia).
    assert (HB : CEIL + 0x800000 <= bv_unsigned sp <= TOPMAX + 0x800000) by (unfold CEIL, TOPMAX, usp in *; lia).
    destruct (resx_init (segments_reserved segs) brk0 mbase sp lim inp HA HB) as (E1 & E2 & E3 & E4 & E5).
    eexists. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. exact E5.
  Qed.

  (* [comment removed for export] *)
  Lemma atop0 : atop model0 = usp - 8388608.
  Proof. reflexivity. Qed.

  (* [comment removed for export] *)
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

  (* ---------- FULL0 through Lib/InitMem ---------- *)
  Let wlo := stack_window_lo (in_kernel inp) mbase draw.
  Lemma wlo_facts : usp - 8388608 <= wlo <= usp + 2244095 - 8388608.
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
    intros a Ha. pose proof wlo_facts. rewrite FULL0_at. unfold STKW in Ha.
    replace (Z.leb usp (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb wlo (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  Qed.

  Lemma FULL0_low : forall a : word, bv_unsigned a < usp - 8388608 -> FULL0 a = None.
  Proof.
    intros a Ha. pose proof wlo_facts. rewrite FULL0_at.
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
    pose proof usp_fit. pose proof usp_lo.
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
    intros off bs Hlo Hhi (_ & _ & H) i Hi. pose proof TOP_hi. pose proof usp_lo.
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
    intros off bs Hlo Hhi Hvis B. pose proof TOP_hi. pose proof usp_lo.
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

  (* a word of the block at [off] *)
  Lemma kw_le8 : forall b k v off,
    Mem.bytes_at segs FULL0 off (Mem.le8 (edenot E0 v)) ->
    bv_unsigned (edenot E0 b) + k = off -> usp <= off -> off + 8 <= TOP ->
    (forall x : word, off <= bv_unsigned x < off + 8 -> argH0 E0 x = false) ->
    kentry_ok segs E0 Mr0 (KWord (SA b k) 8 v).
  Proof.
    intros b k v off B Hw Hlo Hhi Hvis. pose proof TOP_hi. pose proof usp_lo. pose proof (u64_range (edenot E0 b)).
    cbn [kentry_ok]. split; [lia|].
    split; [unfold flat, estart; cbn [a_base a_off]; change (Z.of_nat 8) with 8; unfold sp_window_hi in *; lia|].
    rewrite adenot_SA, Hw.
    assert (Hh' : off + Z.of_nat (length (Mem.le8 (edenot E0 v))) <= TOP) by (rewrite Mem.length_le8; lia).
    assert (Hv' : forall x : word, off <= bv_unsigned x < off + Z.of_nat (length (Mem.le8 (edenot E0 v))) -> argH0 E0 x = false)
      by (intros x Hx; apply Hvis; rewrite Mem.length_le8 in Hx; lia).
    pose proof (rdn_Mr0 off (Mem.le8 (edenot E0 v)) Hlo Hh' Hv' B) as R.
    rewrite Mem.length_le8 in R. exact R.
  Qed.

  (* a word of a word list of the block *)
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

  (* a blob of the block *)
  Lemma kb_at : forall b k n kk off,
    Mem.bytes_at segs FULL0 off (eb E0 kk) -> Z.of_nat (length (eb E0 kk)) = n ->
    bv_unsigned (edenot E0 b) + k = off -> usp <= off -> off + n <= TOP ->
    (forall x : word, off <= bv_unsigned x < off + n -> argH0 E0 x = false) ->
    kentry_ok segs E0 Mr0 (KBlob (SA b k) (ELit n) kk).
  Proof.
    intros b k n kk off B Hn Hw Hlo Hhi Hvis. pose proof TOP_hi. pose proof usp_lo. pose proof (u64_range (edenot E0 b)).
    assert (Hst : estart E0 (SA b k) = off) by (unfold estart; cbn [a_base a_off]; lia).
    assert (Hl : elenZ E0 (ELit n) = n) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.elenZ_lit; unfold sp_window_hi in *; lia).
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

  (* [comment removed for export] *)
  Lemma Mr0_below : forall a : word, usp - STKW <= bv_unsigned a < usp -> Mr0 a = Some (Z_to_bv 8 0).
  Proof.
    intros a Ha. pose proof usp_lo. pose proof len_av. unfold STKW in Ha.
    rewrite Mr0_visible; [apply FULL0_win; unfold STKW; exact Ha | lia |].
    destruct (argH0 E0 a) eqn:Hb; [|reflexivity]. unfold argH0 in Hb. pose proof SB_lo. pose proof len_ev. pose proof W_range.
    apply orb_prop in Hb as [Hb|Hb]; apply andb_prop in Hb as [Hb _]; apply Z.leb_le in Hb; lia.
  Qed.

  Lemma stack_window_ok :
    kentry_ok segs E0 Mr0 (KWr (SA e_sp0 (- STKW)) (ELit STKW))
    /\ kentry_ok segs E0 Mr0 (KZero (SA e_sp0 (- STKW)) (ELit STKW)).
  Proof.
    pose proof usp_lo. pose proof usp_hi.
    assert (Hst : estart E0 (SA e_sp0 (- STKW)) = usp - STKW).
    { unfold estart. cbn [a_base a_off]. pose proof u_e_sp0 as U. unfold uE in U. rewrite U. lia. }
    assert (Hl : elenZ E0 (ELit STKW) = STKW) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.elenZ_lit; unfold STKW; lia).
    assert (Hfl : flat E0 (SA e_sp0 (- STKW)) (elenZ E0 (ELit STKW))).
    { unfold flat. rewrite Hst, Hl. unfold STKW. lia. }
    split; cbn [kentry_ok]; (split; [exact Hfl|]); rewrite Hst, ?Hl.
    - intros d m Hd Hdm. apply store_ok_of_all; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.u_small by (unfold STKW in *; lia); [unfold STKW in *; lia|].
      intros x Hx. unfold wview. rewrite (Mr0_below x) by lia. discriminate.
    - intros i Hi. apply Mr0_below. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.u_small by (unfold STKW in *; lia). lia.
  Qed.

  (* the argv words, the auxv words and blobs, AT_RANDOM: every one is below SB and at or above the auxv, or below
     the envp array: never hidden *)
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
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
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
    pose proof u_e_str0 as U. unfold uE in U. pose proof SB_hi. pose proof TOP_hi. pose proof usp_lo. pose proof SB_lo.
    unfold InitMem.argv_ptrs. rewrite (str_ptrs_hd _ _ Hav0).
    change (InitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp)) with SB.
    apply bv_eq. rewrite U. apply u64_lit. pose proof SB_bnd as SBB. clear - SBB. lia.
  Qed.

  Lemma argv0_word_ok : kentry_ok segs E0 Mr0 (KWord (SA e_sp0 8) 8 e_str0).
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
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

  (* [comment removed for export] *)
  Lemma argv1_word_ok : kentry_ok segs E0 Mr0 (kw_argv1 e_argv1w).
  Proof.
    unfold kw_argv1.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range. pose proof TOP_hi.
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
        pose proof SB_bnd as SBB. clear - SBB HL0. lia.
      - rewrite (str_ptrs_one _ _ (Hc2 eq_refl)). reflexivity. }
    exact (kw_u64s e_sp0 16 e_argv1w (usp + 8) _ 1 P1 Hj HN S1 S2 S3 S4).
  Qed.

  (* ---------- the auxv ---------- *)
  Lemma auxb_eq : split_lit e_auxv = (fst e_auxb, snd e_auxb).
  Proof. unfold e_auxb; destruct (split_lit e_auxv); reflexivity. Qed.
  Lemma auxk_eq : snd e_auxb = 24.
  Proof. vm_compute. reflexivity. Qed.
  Lemma auxb_u : bv_unsigned (edenot E0 (fst e_auxb)) + 24 = usp + 8 * argc + 8 * envc + 24.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev.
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

  (* the auxv ends at or below AT_RANDOM *)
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
    intros j v Hj Hv. pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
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
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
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

  (* [comment removed for export] *)
  Lemma atrb_eq : split_lit e_atrandom = (fst e_atrb, snd e_atrb).
  Proof. unfold e_atrb; destruct (split_lit e_atrandom); reflexivity. Qed.

  Lemma atr_estart : estart E0 (SA (fst e_atrb) (snd e_atrb)) = InitMem.rnd_addr rz sp argv envp.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    pose proof (split_u E0 e_atrandom (fst e_atrb) (snd e_atrb) atrb_eq) as Hs. rewrite u_e_atrandom in Hs.
    assert (Hak : 0 <= snd e_atrb <= 456) by (vm_compute; split; discriminate).
    rewrite rnd_eq in Hs. specialize (Hs ltac:(lia) ltac:(lia)).
    unfold estart; cbn [a_base a_off]. rewrite rnd_eq. lia.
  Qed.

  Lemma atrandom_ok : kentry_ok segs E0 Mr0 (KBlob (SA (fst e_atrb) (snd e_atrb)) (ELit 16) K_RND).
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. pose proof SB_lo. pose proof SB_hi. pose proof W_range.
    pose proof atr_estart as AS. unfold estart in AS. cbn [a_base a_off] in AS. rewrite rnd_eq in AS.
    destruct pieces as (_ & _ & _ & _ & P4 & _). rewrite rnd_eq in P4.
    apply (kb_at (fst e_atrb) (snd e_atrb) 16 K_RND (usp + 8 * argc + 8 * envc + 456 + 8 * W));
      [exact P4 | change (eb E0 K_RND) with (at_random_bytes (ed_random draw)); rewrite length_at_random_bytes; reflexivity
      | exact AS | lia | unfold L0 in *; lia |].
    intros x Hx. apply not_argH0_mid. lia.
  Qed.

  (** the stack image's bytes at AT_RANDOM (MainEntry's hidden range) *)
  Lemma rnd_wrap : forall i, 0 <= i < 16 ->
    FULL0 (Z_to_bv 64 (InitMem.rnd_addr rz sp argv envp + i))
    = Some (nth (Z.to_nat i) (at_random_bytes (ed_random draw)) (Z_to_bv 8 0)).
  Proof.
    intros i Hi. pose proof usp_lo. pose proof SB_lo. pose proof SB_hi. pose proof len_av. pose proof len_ev. pose proof W_range.
    destruct pieces as (_ & _ & _ & _ & P4 & _).
    pose proof (full_of_bytes (InitMem.rnd_addr (kb_rseq (in_kernel inp)) sp (in_argv inp) (in_envp inp)) (at_random_bytes (ed_random draw))
                  ltac:(rewrite rnd_eq; lia) ltac:(rewrite rnd_eq, length_at_random_bytes; unfold L0 in *; lia) P4 (Z.to_nat i)
                  ltac:(rewrite length_at_random_bytes; lia)) as F.
    rewrite Z2Nat.id in F by lia. exact F.
  Qed.

  Lemma kimg_ok : kentry_ok segs E0 Mr0 (KImg (img_lo A) (img_hi A)).
  Proof.
    pose proof usp_lo. pose proof (if_hull _ _ _ IMG) as (H1 & H2 & H3 & H4). cbn [kentry_ok]. split; [lia|]. split; [lia|]. intros i Hi.
    unfold Mr0, Mr, mrestrict. destruct (hid A argH0 E0 cs0 model0 (Z_to_bv 64 i)); [reflexivity|].
    apply FULL0_low. rewrite u64_lit; lia.
  Qed.

  Lemma rw_window_ok : kentry_ok segs E0 Mr0 (KWr (SA (ELit 0) (rw_lo A)) (ELit (rw_len A))).
  Proof.
    pose proof (if_rw _ _ _ IMG) as ((R1 & R0' & R2) & R3).
    assert (Hst : estart E0 (SA (ELit 0) (rw_lo A)) = rw_lo A) by (unfold estart; cbn [a_base a_off]; rewrite edenot_lit, u64_lit; lia).
    assert (Hl : elenZ E0 (ELit (rw_len A)) = rw_len A) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.elenZ_lit; lia).
    cbn [kentry_ok]. rewrite Hst, Hl. split; [unfold flat; rewrite Hst; lia|].
    intros d m Hd Hdm. destruct m as [|m']; [reflexivity|].
    assert (Hu : bv_unsigned (Z_to_bv 64 (rw_lo A + d)) = rw_lo A + d) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.u_small; rewrite Nat2Z.inj_succ in Hdm; lia).
    apply store_ok_of_all; rewrite Hu; [lia|].
    intros x Hx. apply R3. lia.
  Qed.

  Lemma atr_ptr_eq : Z_to_bv 64 (InitMem.rnd_addr rz sp argv envp) = edenot E0 e_atrandom.
  Proof. apply bv_eq. pose proof u_e_atrandom as U. unfold uE in U. rewrite U. pose proof usp_lo. pose proof SB_lo. pose proof SB_hi. pose proof TOP_hi.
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
    pose proof usp_lo. pose proof usp_hi. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof W_range.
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
      apply Forall_cons; [apply kr_ok; rewrite uE0_sp; lia|].   (* [comment removed for export] *)
      apply Forall_cons; [apply kr_ok; unfold eaddz, uE; rewrite mkAlu_denot, edenot_lit, u_add64, u64_lit by lia;
                          pose proof u_e_atrandom as U; unfold uE in U; rewrite U, rnd_eq; rewrite Z.mod_small by (unfold sp_window_hi in *; lia);
                          unfold sp_window_hi in *; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_atr8; unfold sp_window_hi in *; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_sp0; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_pd; lia|].   (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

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

  (* [comment removed for export] *)
  Let pdu := usp - usp mod 4096.
  Lemma u_stkwin : uE E0 (eaddz e_pd STK_OFF) = pdu - 8388608.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof u_e_pd as U.
    unfold eaddz, uE in *. rewrite mkAlu_denot, edenot_lit, u_add64, U. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (bv_modulus 64) with (2^64)%Z. unfold STK_OFF, pdu. rewrite Zplus_mod_idemp_r, Z.mod_small by lia. lia.
  Qed.
  Lemma u_stkwlen : uE E0 e_stkwlen = STK_WTOP - pdu.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof u_e_pd as U.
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+RIp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000p,4segsp,1Ap,2php,3IMGO4g001<S10Q10g001WS11g0023S12g002QS13p,1AO1O2S14Q11Q!s7'g003_S15!sE,6O2S17Q10!sM$5!sM+4mS18g005JS19g005hS1:g006MS1;O1O1S1<Q19Q1:!s%1!sB&=O1S1>O1S1?O1S1@O1S1AO2S1BO2S1C!u0%72S1Dg007LS1Eg007jS1F!tz+!t+7!s%%!st$GO1!s$,S1HO1S1IO2S1JQ12O3S1KQ1DQ1EQ1F!uN+Q!sH%L!sH&MO2S1NO2S1OO2!uy$7Q1O!v&%g008JS1Pg009Qp,1Ag00:ep,3cs0O3S1Q!vD$<1S1Rg00<NS1Sg00=^S1T!t=-!wN-UO1Q!sJ$>;!s7%VO2!w:$Vg00?KO2S1WO2S1Xf!tV/CQ1NQ!s:%!s1%0Q1KQ1M!s:&KQ1Mg00@U!yA;!xG'2g00AcS1Y!t_'!s<$!s4&Q18Q!x<$g00C5S1ZQ!s%,!xA,[O1S1\O1S1]O1S1^O1S1_O2S1`O2O2g00CZ!s{$!w|;!s%kZ!s%O!u2&aO1S1bO1S1c!yM/O1S1d!s71!s$]S1ep,3usp!v'$Dj!v'$R!s9%!v47b!sc1fO2Q1`!sb$F:S1gg00FXS1hg00G8!{-$EO2S1iO1S1jg00GXS1kQ1ig00H8S1l!sI%g00HXS1m!z9,1S1ng00InS1oQ1R!|m-UO2S1pO1O4Q!sp$Q!sk'Q1m!sP$Y!~l+KBS1q!}P1!~;$rO2S1sO2S1tO1S1uQ!t2&!yo+qQ1pQ1rO2O2!t7;Tp,3pdu!yOI!~E$vO1S1w!wH7xO1S1yO2S1zO1S1{!t^'zQ1Tg00K_S1|!t=%O2O2S1}O1S1~!uwC!u=$z!u=$S20O2S21O1S22!ud7}!ud+S23O4g00LoS24Q1iO1O3!s$%S25Q1j!}Q'Pf0O1Q!~m%WO2i201lpB0120g00MOS26!t`$T!y`'F!s/'IO2S27O2S28O2!#5C$!vi&28O3S29eS2:Q29Q!sh$g00Mig00NeS2;p,3inpO1p,5mbasep,4drawO3S2<!sr-wloQ2<O3S2=eS2>Q2=!sr%!ul$F!s+$Rp,4argcp,4envcO2!x6$!}0'O2S2?Q1<O2S2@g00O]S2A!sH$=O1p,4rbit!wP$2B!tE,1WQ2BO3S2CeS2DQ2C!u7+P:S2!{L&PZQ!u=,!zQ&;O1Q12n010!s#$20000S2F!t$,!t>$Q2FO3S2GeS2HQ2G!t'+QPg00RXS2I!v+'1g00SSS2J!t6'g00TIS2K!s6-U?!tS+4S2L!t:,2SBQ2LO3S2MeS2NQ2M!t8+V7S2Og00VWS2Pg00W7g00WZS2Q!|e$O1S2Rg00X8S2SQ1hQ2RO1S2Tg00XTS2Ug00Y3S2VO1Q!ti,Q24!sN&WO4O2S2XO1S2Y!t^-L1Q2YO3S2ZeS2[Q2Z!x:&2OQ2PQ2RQ2SQ2TQ2V!s|0!st&\O1S2]!st/0Q2]O3S2^eS2_Q2^!st1TQ!vD,O2S2`O1S2a!wP-envcQ2aO3S2beS2cQ2b!sh4J!sh/dO1S2e!sh-argcQ2eO3S2feS2gQ2f!w$+YRS2hQ2QQ1GO1S2iQ!xC-O2S2j!{K-TOPQ2jO3S2keS2lQ2k!tW'hQ2ip,2spO2S2m!sY-uspQ2mO3S2neS2oQ2ng00Z<S2pQ!vH%q!#<c$Q2]O2S2rQ2pQ!uy%s!s?'aO2S2t!s?$!uP$u!s?'eO2S2v!s?$!x1$w!s?'YO2S2xg00ZaS2yQ1<Q1_O2S2zg00[IS2{Q12!|y&|!sZ&1_O2Q!s?&`O2pB1!{x$}!s/'~!sN'<O2S30g00[eS31g00\AS32!t2%f1O3pB0000i212HapB0121S33Q30Q31!si'`O2S34!t$%pB1!sI$5Q!tw&AO2S36Q!tg,A!tg,B!tg+37!s/'8!t&&!tR&A!tR,!tL'9!tL1BO2S3:!tL1;g00\eS3<!#6/-3=!sY%!#=A&!sg'!sB$>!w2'7O2S3?!su+!tb$@Q3<!#;I,!sW$AQ14Q!s]+1JO2S3B!s]1CQ3<Q!#5[&3D!t0'?O2Q3!#Bz%Q2@O2S3E!s_1F!t>$!#F8/3G!t8'!#I8+3H!tO-LO2S3I!sn1J!#:r%24g00]VS3KO1Q1hQ3KO1g00^BS3L!|D%^`S3MQ1Ef2O2S3Nf1g00_>S3OQ1EO1O4S3Pg00_\S3Q!s8$g00`:S3Rg00`^S3S!s;'aIS3Tg00ahS3UQ3Ug00bHS3Vg00bhS3W!t<%cSS3X!tj$;O2S3Yg00d6S3Zg00d]S3[Q1EQ!sG&!#E[%2S3\g00e@S3]!sD$YQ3\O3S3^O!#<Y$ecS3_O7g00fCQ!t^&Q3VO2S3`g00fef0f2Q26Q2Eg00gWS3!#4A%!s6$h7f0f2O2Q3aO3dg00hc!tL$2f1O3O4S3bi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zr$5i264__x2!s4$6!#?O&DQ1Ef0Q1Rf1Q1Tf0f!u]$cO2O3!{-$5!s+$6f0!z9-!xk+i277__arith!t@$7i286__sat5!s6$8i29!s6%6!s6$9i2:!s6%7!s6$:i2;!s6%8!s6$;i2<!s6%9!s6$<i2=7!s6$10!s7$=i2>!s7&1!s7$>i2?!s7&2!s7$?i2@5cstr!s5%@i2A!s5$!sU%Ai2B!s5$!su%Bi2C4cstr!s4$Ci2D7heq_us!vn%Di2E!s7$TOP!s7$Ei2F8heq_argc!s8$Fi2G!s8$env!s8%Gi2H6heq_L!t2%Hi2I!s6%!tQ%Ii2J!s6$SB!s6$Ji2K!sh$rb!w~&Ki2L5heq_W!s5$Li2M!tT$wlo!s7$Mi2N!s7$pdu!s7$N!#Px&!}c+pO3g00iBS3d!s?1E!#C|&RQ1TQ1o!#D&$nO2!s8+!#E$1f0!#E#+3eQ1u!sQ,~Q1{!s4+23Q22O2Q12O!s$&!#E%-O1z!z5$OQ!#D@%!#CR$!#B;$!#A<$!#@0$!#>V$!#=f$!#=&$!#<F$!#;]$oQ2nQ2qQ2rQ2sQ2tQ2uQ2vQ2wQ2xQ2zQ2~Q33Q35Q36Q38Q39Q3;Q3=Q3@Q3AQ3CQ3DQ3FQ3GQ!#4D,Q!#4?-Q3PQ!#3d%Q3R!}z,TQ3U!s%$VQ3W!~Z$!~`&g00i^S3f!su$yO2S3gO3S3hQ3ZQ!#3J%!sP%\Q3gO3Q!#32$Q3_O7Q3`Q3b!x0$!zk%3!s+$4!}e%!}]5!}V$!t3$!w:%f1!s3%!}d7!#LB&|O!t%%!|~%!|t%!|j%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!zl%C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!zk+TQ1|!vQ&iQ1}O3Q!zk%3i!ze5!#3z+1S3j!zo$S3k!zr;!{V-rO2S3lO2S3mO1S3n!{#$S3o!{g2!{-,3e!{-=!{%~!{%Y3<Q28Q1I!#?,'28O2!#<},F!sE'S3pO2S3q!#=0-g00jAS3r!#@+/sg00jbS3t!wl'I!#]B$3uO1S3v!#EX/1RQ2A!sH$q!sj0wO!#@P$!zR$000S3xg00k;S3y!sN0z!#B`&!s4${Q10Q3?Q2{Q27!s:&|O2S3!#D\&3~g00kbS40!sl/41!sl$!tu$2S42Q10!s7&27!v5%27!x;&!sn&43g00lIS44!sn05Q3u!uk&3w!uk$!sV'6g00loS47!sV08!sV,2!s@&!sY,9g00mUS4:g00n1S4;!sa0<eS4=Q4<Q3r!x-+!vz'!s7$!vw,!x/+4>O2Q3p!vt,Q3y!sc,!v[%qQ2{Q3!t4%O2S4!#Do%Q40!sP+!v?/3!#EU%3p!v?0Q44!t#,!uY'4>!v1-Q47!sH53pQ28!sH,:Q4;!u3,@eQ4@Q3r!#D~14A!un,!s@,!ut-!sU2BO!#E:$!w/,CQ3y!sL3D!v-'I!u_$L!v-+!#F_%S4FQ40!s\3G!v:01L!|b&L!yS2HQ44!sa3I!vF-B!yQ0JQ47!sT3K!sT,1L!#5/+!sZ+L!v[&!s]2MeS4NQ4M!yK$!#IE%4OQ!}`,<!}`%4PO1!ya'?!vk'<!ya$!s\'QO!#Ii$!tB,R!yd$!sF'SQ2|!v_$E!}D$@!s=$O2S4T!sV'U!yj$!sV'V!vS$!tN$!va+<!t0$!}6$@!va2W!yx$!sc'XQ4P!v['Q!v[0Y!y~$!sN'Z!sN,2@Q2?!sN,[!z+'!sQ'\eS4]Q4\!z/$!#MG/4^!z/-3!z/7!sU1_O!#Ml$!t;,`!z/$!sL1a!z/'B!uq$J!z/+b!s\'c!z/$!s\1d!z/1J!z/&J!vL2e!z/$!sa1f!z/-_!vR0g!z/$!sT1h!z/-J!#eo+!sZ+i!z/'!s]1jeS4kQ4jf4Q26g00o<S4lg00obS4m!#7^&O2Q3{eS4nO1S4oQ4bf;Q26Q4lQ!sJ&!yP$Q2|eS4pO1Q4TfBQ!sT%qQ4EfI!s3&rQ4?fP!s3&sQ3}f5Q31Q30fZ!#KZ$i2P1!#UQ$PQ30Q3:pB112PS4tf[Q!t%$37f8!sZ&_!sZ%!sU-4!sU'uf`!sU%2}p-0Q!#B=%!s%DkQ3Kg010CS4vg010oS4wQ1Eg011XS4x!s1%2A!s-&bS4y!#PA&4zg013@S4{Q1EQ2U!s%IVO1O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O2S59O3Q!ts$Q!tI%56O2S5:!s4&2VO2S5;O3O3Q4v!sO0!tQ%58O1S5<O1S5=O2S5>!ss1<O2S5?Q!uq$Q4z!s='7O2S5@O3S5AO3O3g013iS5B!t-4V!v:$5CQ5;!sL$4US5DO2S5E!|H$5F!w9%!ti-!t7'5:O3S5G!s_$!sE,59!s/'@!tY'0O2S5H!uW$!s|'I!s|&!s/,F!#Iw&!#j:&!#J#+LQ1E!s+=MQ1Ef!u{$Jf=Q!#WI'f=!sA&!v#$K!s7%!sC+2!sj1!s>%!sY+9O2S5LO4f4!sY,O4f1!tSB!wd$M!t606!sA&!xv$N!tS23!tS@:O2S5OO4f5!sG:;O2S5PO4!s$%!#MC&g015AS5Q!#MH7!s=9g015eS5!#M{9!#N:?!#N+$IO2S5SQ3Z!s7'!xR$T!#Mt%O6S5Ug016IS5VQ3U!#O7C!#[1$aO2S5W!#N|'g016kS5!sB$5S!sK'ZQ1?!{#%YO3!s;-=O1S5ZO2S5[!#OL'O8Q!tN'!u~<7NS5\!u~U5Tg0182S5]!tR-!#3|$5^!tM&S5_!skB^g018YS5`Q5S!u&'7!u&B!s=<UQ!w3I^!#R~+!v{3@O2S5aO3Q5^!vcMQ!v^9g019@S5b!sB7f?O6S5c!twB\Q!v7~!v76Y!v7=cO2O3Q3\!v4OQ!ylWQ5]Q3!yW'!t1C!srF!v]+S5d!su,_O8!u7~Q3Y!u7J!tb-!s}G\!uB+e!u7G!syG!}r+!$-n$!$+e'5fO1S5g!~/%h!tF+i!tBp:Q!t5%jO1S5kO2S5l!xhg!#jX'5gO1S5mO2S5nQ3ZQ!u?-o!t0j!u1$pO2!t,$!u4i!#9G$eO2S5q!ydP!wBA[!tq$T!zXK\!xMa5fO2S5r!t<'!s^Ar!}`$W!#5?5\!tkmq!#3a0!#8rB!w?/!u7D^!vz0O7O8!s$=!#eQFi2Q4__x3!s4$Qi2R4__x!sH%Ri2S4__x!sP%Si2T4__x6!s4$Ti2U4__x7!s4$Ui2V4__x8!s4$Vi2W4__x9!s4$Wi2X5__x1!#yK$Xi2Y!s5$!#qf$Yi2Z!s5$!#L5$Zi2[!s5$!t^%[i2\4__p!sR%\!#L9M3ug019dS5s!#Of%5!#V@%f5!#Rh'f=O2f6!#\Z,!$<t&f3O2Q2{f3!#Oc&!sc'Q1Tf3f4O2S5u!sm,>O2f5!sm0f@Q2{f4!se3!tJ/?O2S5v!tM/S5!$#k&1Tf5!s@$!#cl+!#G]$x!sP'y!t9'!sB$6O2S5zQ!s<2@O2S5{!s3&!t=$|!tU&AfBO3S5}!s5&@fAO3S5!$$5$ef;O2S60!sQ'Q12O3Q10Q!sq$!sR$!#XN%!vL&eQ1Tf>!t/$6!$@@%61f>!sL%!t-%!#ZQ$6!#UE'!s+t!#m%'!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\f0Q3?Q4BQ4>Q3wQ2e!$/0'a!$/|&!#]l,!#VR+3p!#dU'fMf8fSf7fYfZf^fdfefifjfufwp+01AO!#mD$7i2]!#x$%!}S%]!s+$?i2^2z!#ye$^!s+$!#no$!#n{$^i2_2H!~1%_i2`2H!#oY$`i2a3H14!s3$ai2b3H2!#wE$bi2c3H2!#z>$c!x+0!$:5$1Q28!$'3&!x#'!#da%3O2ei2d3H3!sr%di2e3H!#pn%ei2f3H!#q%%fi2g3H!#q<%g!t:%i2h3H2!#{o$hi2i3H2!tn%ii2j3H!#4A%ji2k3H!#4T%ki2l3H2!#y?$l!u6'm3H1!tB%mi2n3H1!tB%ni2o3H1!tB%oi2p3H1!u]%pi2q3H1!tI%q!s+$ai2r3H!w0&ri2s3H!#|?%si2t3H!#|]%ti2u3H!#|{%ui2v2H!tH%v!s+$`i2w2H!t@%wi2x2H!t?%xi2y2H!t>%yi2z2H!u`%zi2{2H!tC%{!s+$_i2|2H!t;%|!s+$!#tbR!y=%!#thy!y4,!$Bd&Q11!s1%!y:'S63!y=+1F!#w-&IO2S64!~M&5O2S66eQ6!#x,$!sQ&f0!sM$!sJ&7!#sm~!#sm:<fD!tR&1Q12fD!#sS0fF!#7]%!#3j-g01:AS68fE!s`/EO2S69!sc-qfG!sc6!#u/0<!vK0:!sa%!w-+!sr+64O2S6;!sn/S6<!#un0rfK!t]%!#fl&fL!#fe-f!#m&&Q1F!s2+!#pg,!s:&!#fU%!uv+M!ti&=!$8K$6=!uI0Q40!sH&!#fW0FfN!s^&>!#8S%>!#p~2!sH&!#e~,qfO!x|,!sN'7!s;'!sN,FfP!s9$fP!#q10!s=&S6?eQ6?Q4AQ4CQ4DQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ!#mn$4OQ4RQ4SQ4UQ4VQ4WQ4XQ4YQ4ZQ4[Q!#jo&!wj0@Q!#xa,!s=$!#xa/!sO,AO!w~%!#=h'6BQ3y!sI0C!w4&6;!vz$!#>a&S6D!sY'EQ40!sY0F!w/064!v}&4!#j`06GQ44!s^0H!v_,6A!#j]-6IQ47!sQ0J!sQ-!sk&!sT,K!w2%!sW0LeS6MQ6LQ4^Q4`Q4aQ4cQ4dQ4eQ4fQ4gQ4hQ4iQ4kQ4jQ3sQ3xQ3zQ3~Q41Q43Q45Q46Q48Q49Q!#xr$4oQ3}f;!#j9$6NQ4bQ4qQ6DfIQ4pO1S6OQ4TQ4sQ4EfW!sL&P!zu0t!ti&Q!zu&Q!vy&f6!#jM%c!#jM/4tfd!#jp'9!sI&h!sI1ufi!#jd,!s%%Q!#EQA!#eG$B!#fN2!#f+%!~3$R!#i%+!sE14~O2S6SO3S6TQ!#i+%5DO2!s|36R!s/'S!sM0!#fc,!#f_>!#cq%3!s626Q5LO4!#f>;5Q5KO4f:!#f4>MQ1Ef!uZ$Uf:!sf2:Q5O!sZ$:!t,8:Q5N!t,3O!#eO'!#\vz\!#\v6YO3S6V!#Pl&jO2S6W!#\|M!#W>Q1aO1S6XO1O2S6!#Om&S6Z!#S=Ci!#VVh!tI'[Q3ZQ!tO-\!tOD!#X#`6W!#R$/S6]!#V#Y!#TQ]!uz'1[O1S6^O2S6_!t^+`Q!#e$9<O6S6aO7!sF;=O6S6bO7S6c!yBa!ts$5[!t`+d!#YA~!v%$=O2S6e!t?+f!uY;>O6S6g!#Y5,!t1A!t'$3YQ5SO3!}$$!#b='6h!#W]X!#WU$!#WM$!#WE$!#W=$!#W5$!#W,$!#V}$!#Vt$!#V?$i2}4__p!#8/$}i2~4__p!#Vi$~!#80J!#T{'2!#T{+1!#VG21Q12f:O2S6iQ5x!sW&;f<O3!s2&:f;!s2,!#Sj'!#HE&!sa%jf@O2fAO2Q6jQ10Q6ifD!#HC'2Af9!#AJ$:!tE'!s+V!#S?`\!s+$}!s+$~f0Q16Q65Q63!#S68Ff|!u#$!#Jg-!#S@'f|Q1q!sG&f`fmfnfrfsf{f}p+01Bp+01MO!#L9$7i30!#S9%5pB2130i31!s7&4!s7$!#Mo$!#S>$!#SV%!s8-_!s+$`!s+$a!s+$!z&%ci323H3!z1$3!w,,Q1qfo!#Eg$!tk$oO3ei333H36!sP$3i343H3!tY%4i353H3!tU%5i363H3!z|$!sS&2i373H!to%3!#PP$d!s+$e!s+$!$Qi$!#S@%!s+$!#UY$i!s+$j!s+$k!s+$!#Ru%!s+$m!s+$n!s+$!$Lj$!$NW$!#RR%!s+$!$Nz$s!s+$!$MV$!$M'$!#R0%!s+$w!s+$x!s+$y!s+$z!s+$!#Qj%!s+$!#Qd]!ul&!#S\$!$GZ~1mf1O1f1O3S6kei382HzpB013!#b}$OQ1EQ67Q6k!{m-!s;'!#QE|68Q1Rf@Q19Q1dO1S6lO2S6m!yp&!#OZ$m!#QA/qQ1RfBQ6l!z9&!#Pd1!#R>=!#Q\%!#QR/F!#QRD6:Q!#Pq3Q1RfK!tR,!$8g,RfL!s>$S6n!$8k/6n!t6&Q1F!s3,!#Q-,!s;'!#Q/1Q1RfM!sx&!}#%S6p!#IC%p!u10Q40Q!sI&!#Q;1Q1RfN!sj&q!sj&r!#MG%r!#QF2Q!sI&!#QG-Q1RfO!sg&s!wb&!$CX/!s<'!#QS,Q1RfP!sZ&!#KL$Q6t!#Q_0Q!s?&S6ueQ6u!#Q`k6@Q6BQ6CQ6EQ6FQ6GQ6HQ6IQ6JQ6KQ!#Nap3r!#5^&!#Vm'!$LL/fp!xf,!s2+!#Vm-p!xd7f!wm'v!xY&v!xY3!sH&!#Vm2r!s^&w!xM&w!#Vm3r!xL4f!xA7f!x@36Qf!x,2!#Pk'xeQ6xQ4o!u80!#Rs&y!u8&y!u~'6NQ3}Q4qQ4bQ4rQ6DfP!#P^$4TQ6PQ4Ef^Q4nO1!{l3{!|~,S6z!s|&z!s|&f7!#Qc%i!#R-2j!#R-':!sI&n!#R-2o!#R-0Q!#@y@!s%3!$9b:>O3S6{!#RQ91O2S6|O3S6}Q!$<8;5=O1S6~O2S70!$:A&?!s/'A!sq'2O2S7!$9z%!$:L%!tc3!$<o'6|!#Ry'!#S=%g01;2S72!s1&[S73!uL$IO2!$;m%!u6170!s:+!$;~/!sF+1O3S74!$;Y'5D!t_$!#T3`8Q!$9+$!#T32!#Sf,>O2f?!$:H,7Q5LO4S75!s</!$;X?5M!sg06!s2,S76f4!ta2?Q5JO4S77O4f?!u;8?Q!$;R0!t{-?!t{1S78!tt1!#U;~!#U;?!$,d,5ZO1S79O1O2S7:O3Q!#UEO!tlc!tW%[O2S7;!tw=!$/W$>!%'4$O3S7<Q5W!$8Gc!#P$F5Y!$$VG5Y!$8Q~!$8Q5[!xJ'fQ1EQ6l!$8E$!v^'6VQ5Y!v>N!#Yff!#Y%f!#XTr!#Wl<AO6S7=!#Wl<BO6S7>!x6E!#W<D!yNAW!$2Kf6f!#\[AeQ5]Q7;!z\5!#W#6!#W/~!s+$Y!s+$Z!s+$[i395__x1!s}$39i3:!s5$!t-$3:!sJ$\!s+$!#=KW!#WU05vf8!#Bs,5w!#?a'f>O2S7?Q2{f>!#@N&!$-u+Rf5!#?z%!#XA&4O2f!$^[,Q5|Q7?Q5~!t<&?f@!#X-'?!#x;$7@!#X1/?O2S7AfHO2fIO2Q7AQ!sG%7?Q11!$,#$!#X;-!#t4$f>!#X;]!#XSx!$+l339!s+$!$Yq$!#Xq%f0!#Xh%1qp+01!#yv%4B!#Cw$!s9%6lO2S7B!sA%!#Y88!sb,!#Y;0!$,a5!sQ&qQ!sx&fCfaf7fgftfufyfzp+01Cp+0!s{%Jp+01Lp+01UON!{K$7p!#Y@+!#Y:$!#Y4$!#U#$>!s8-!#YF;p!#X@%;3H38!s3$;!#YL-Q1Rfu!#Ph,!tt$uO3ei3<3H4!#Y~$<i3=3H4!#V9$=i3>3H40!s3$>i3?3H39!s3$!td$3;i3@3H!#YN$3@!s+$!#Ys$!#Z-%!s+$!#Z#%!s+$!#Yx~!#Yx~!#Yx~!#Yxgo!#Yx'7Cep!#Yr47C!}4-OQ1g!s\$!$e0'!$zw03jf0!#4%$!$z0,!s+$T!%Q>ox!%K24O1O1S7D!s?9!sE'EQ4y!sd$S7FO2S7G!$}F$7HO1S7IQ1{O2S7JQ!$|u:7H!$|o$7KO2S7LO1S7MQ22O2S7N!#R2%O2S7O!uy%!s%&U!|O$U!s`&PO!%H_$wO1S7Q!sO,TQ7G!$Hn$7R!t9$R!sW&SO2Q7Q!t#%T!#SG$7!vk$7DO1S7UO2S7V!#PG%!we+!%/E8!%4b,O2Q!tu$!sy$!sf,g01<DS7WQ1tQ3m!$1h~!$1h968!yr-!uv$XQ!%^p%2!s7&Y!s4's!#^^0S7Z!#^a568!%%s17[Q3HQ!sl+3l!sl3\!#_=3!t_1]!$tQ,r!#;v%^O1S7_!s<'!$q>1r!ty$Q!%_0/!sp$`!$,V,7a!$q>0!sG$bQ!%#7%!s4$c!#V{+7`O2S7dQ2{Q7`!sE&!yR$f!su'g!$qW0!sH$h!su$!#_C$S7i!#ZB&r!su$!yo$`!$-$07j!$qb0!sl$kQ7^!u`'s!$-'-7l!$qb0!sT$m!sT,7`!$qb47n!$qb3!s]$oeS7pQ7o!$|Q0!sA$qQ!w0,!$|Q1r!x=$!%b?0!sZ$r!w0/s!$|Q0!sG$tQ!v}0!s:$u!v}$r!sH&vO2S7w!sj'x!$|_0!sH$yQ!vr0!#cS%7!#cS0S7z!$|_0!sa${!vD,3l!vr0|!$|_0!sT$}!vr-r!$|_47~!$|_3rO2S80eS81Q80!#cY~!#cY{4oQ3}Q!$35,Q!$3-0!$wJ/rO2O2Q7ceS82O1S83Q7wf^Q!s3%4Q7f!#`$'j!#`$2k!#`$3o!#`$2p!$303!#`-l?!#]_@!$3C%}O2S85!#]e+!$34&72!s+$!#^k$!xb$6Q5;O3S87!#_[25@!s/'G!#_m&S!t\'!t3%|O2S88!sz&86Q5CO3S89!tD'!#_/7!#_,=76f?Q77!#^n378f8!#]''!#^R;75!$sK-!$rQ9?Q5P!#^8$!#]L-!#]J~1EQ5r!#Wq+7<!#[K&>O2S8:!#[<d7=!#ZjF!$`l%!x`$;!#ZucR!#UqT8;!$]B06S8<!v]U!#_0$8;Q5^O3S8=!#[^P!#^v]a!#Wy&!#Y<F!s=:!ugK!#aq48;!%S<$8>Q5a!$9tp6[!#ZKI!vDGn!srhhQ3Z!tfkl!z4$n!#]#`!#_uSCO6!#_r<D!sC%!#_o~Q8:!$k<~!$k<,!#_l'S8?!{<D5]Q!$ka'!$8}J!#gA%!%[}$Q5]!s7,!${r,S8@!#a/~!#a/FpB0139p!#`u4B012~i3A4__p!#aL$A!#>T\5w!$gw'>!#@S'^Q!$iO'8A!#`5%7!#Fo'f5O2S8B!#`n/10Q5|fCO2Q!sW+!%Gi'rf6O2S8CfA!#aG-{Q5|Q5}Q5~!#a-/@O2S8DfJO2fKO2Q8DQ62!t+%Q11f?!tC$!$/7$Rf=f>O2!s/%?O!$f}v!#a1~!#a1%!s+$~!s>$A!#a='7eQ7uQ4BQ7rQ7`!#`|6!#`oCQ3lQ1s!#VH'f[f8!#`p4Ep+01Ip+01Kp+01!%_H&!#^`$!#_-$!$;3Yp!#_++;!wt$tQ3mO!#_+$3<!s+$=!s+$>!s+$!#`/%!s+$!#`$~!#`$~!#`$~!#`$~B212NO3Q11!#_#+3mQ1t!#[|%vO1S8!$&+$7WQ1zQ7H!#ZC~!#ZC97XQ!#Yb77[Q!#Y40!#5X3!$X'05H!#KA285!$+9%!$X63!$'#>MQ1Ef3O2!#JA/!$%R24Q6U!#Jw&N!#J4[!#;{E8:!#=-J!%0vPX!vH$XO2S8F!#DR'!#DTa!%6\%]!wB$:Q8F!%eb+!s}`[!sw&!#K_%fO2S8GO3Q5]g01=gS8H!sM$!sD%<O2S8IQ2QQ1^O1O3S8J!#DLgq!wTQ!#DL9_!#Cp:6!#Cp/!v-Ah!x0$!%in$]!uq,7EO2!s1'FO2O3S8KQ3gO3S8L!xQ-!#@x]!%&#41Q12!%vS$!%#V&5O2S8M!#<]-!#>t%1Q5u!#4;$1Rf4Q!&:p'!#>]%5O2Q10Q8Mf!$yN%1Tf5!%kH$7H!#>@E!#=h<\!$Pp$!$|N&!#v$+,3pduf6fJfQfRf]O!#7\$!%l:X!#7t~!#7t3!#mk'7HQ1zO2Q!#7l+21Q7L!$KT~8!&;2'8N!#jZ&zO2!#iz+20!#iz18O!#8J_68!#p8'8P!#e%&H!t@/7K!t@3Q!#k6,!t|'R!#fh,z!#fb+20!#fb%!sN'S!#f\,8TQ3y!sA,U!#fV/8SO2S8VQ2{Q8S!sH&WO2S8X!sd'YQ40!sd,Z!#fP/8S!{M%8S!#fP08[Q44!s[,\!#et+20!#fJ-8]Q47!sN,^!sN,8SQ1z!sN,_!#f>&!sQ'`eS8aQ8`Q3r!vx,b!v<,7H!v<,7K!v<%!sN+c!v</dQ3y!sA,e!v<1cO2S8f!v<$c!sH&gO2S8h!sd'iQ40!sd,j!v<1c!v<&c!v<2kQ44!s[,l!#i2,K!v<0mQ47!sN,n!v<-cQ7H!sN,o!v<&!sQ+peS8qQ8pQ7qQ7sQ7tQ7xQ7yQ7zQ7{Q7|Q7}Q7~Q!#ir$7]Q7aQ7bQ7gQ7hQ7jQ7kQ7lQ7mQ7nQ!#n2$!#j>~!#j>~!#j>;Q83Q7fQ84Q7wfe!#i~%rQ8hfl!s3&sQ8X!$ur'y!#j32z!#j3'<!sI&~!#j31p+01@!#j66!#RfE!#j&06R!$Iz&3O2S8t!#iV-!#i=+:!s8't!#iq&4!sf'|!#E'+!#h|W!#D^%!#ht05K!$Gb-f9!sC1Nf9!sC1!#hN-!$v875O2S8u!#iJ8!tO&!t22L!t2?!#FNE!$mFb:Q5ZO1O2S8v!#B0'!#AO8;O6S8w!#BP[6a!#\YA:Q5`Q!#i^d!#f/J8L!#f/+8=Q7:!#hb~!#hb'!w<+!$Kt%8x!w<'6b!ui~!ui%!#Ez$6_!&0p%!ut+>Q8x!#hoj6_!#KA+5[Q8v!#KAK!#fFS!$tm$c!#LCg5[Q!#L8%Q!#KmK!$wt[8?!|r;@!#KC/!#dO8!#dIu!#c}/pB013Ai3B4__p!$FB$Bi3C4__p!s~$3C!#8WQ0Q5zf9O2Q10f;Q2{f9Q1!#d4$!#cO&!#@x%8Bf;!#cw06if>!sN/1Tf:!&8$'8Cf<!sU/D!$w1%Tf9!sn%!#c|%60fBO2fC!#c[';!#Lb3<!#Lb$!#MO$<O2fG!sS+:f;!t=$f:!t<$!#d0b!#cvZ!#cR5!s+$B!s+$C!$wb-8WQ8fQ3|Q8cQ8S!#N,$!$wV4Q7KQ20!#cD+?f8fof7fup+0!$FO$Wp+01Zp+01[p+01fO!#M%$7i3D!$wS%!#af$Dp!#N&+^pB!$EK7!#`:$!#`d$!#a6$!#a`$fp!#b\+>i3E3H4!s{%Ei3F3H5!#bj$FQ11!#Mg$O2ei3G3H5!sL%Gi3H3H5!sf%Hi3I3H5!#cW$Ii3J3H5!#cj$J!sl%i3K3H5!#P%$Ki3L3H5!#eX$Li3M3H4!$E`$Mi3N3H4!$Fn$Ni3O3H4!#f,$O!th'P3H4!tB%Pi3Q3H4!tB%Qi3R3H4!tB%R!s+$!#e^~!#e^~!#e^Z!#T\c3Di3S!yu&!w<%S!sO$!#Ts~N!#Ts&LQ21!#Ts'g01>J!~c%Q1U!$AN+S8yQ7V!#U0}8NQ!#TXC68!$D9'8z!#T+&R!#T:/S!#T:2{!#U608!$ET'8!&[5'U!sh0P!sh3}!#Ul58PQ!#U<'!#Nhj8bQ8dQ8eQ8iQ8jQ8kQ8lQ8mQ8nQ8oQ!#O|$8RQ8TQ8UQ8YQ8ZQ8[Q8\Q8]Q8^Q8_Q!#S^'!uZ+~!#Vt,U!#S^,P!#Vt%!sN&90!#S^,91Q3y!sA,2!#S^/90O2S93Q2{Q9!&Oc$S94O2S95!sd'6Q40!sd,7!#S^/90!#9X$90!#S^098Q44!s[,9!#S^,P!#S^-9:Q47!sN,;!sN,90Q1U!sN,<!#Vt&!sQ'=eS9>Q9=Q3r!yZ+9?!#Vt,R!v<-S!#Vt%!sN'!&;T-9AQ3y!sA,B!v<1@O2S9C!v<$@!sH&DO2S9!&?C&9FQ40!sd,G!v<1!&;Z%9!&;Z19HQ44!s[,I!v<-S!v<0JQ47!sN,K!v<-@Q7R!sN,!&?'&!sQ+MeS9NQ9M!#V+~!#V+~!#V+@9EQ84Q95Q8rQ8XQ8sQ8hfs!#V'$9OQ7ffz!s3&PQ7wf;!#Um$p+01J!#Up-S9QQ4tp+01K!%N[$9RQ37f>!sU,O!sU1S!#VJ%!$|+$S9T!#VM7!#DzE!s%_!$B;9!&9gC6~O1S9UO1S9VO1S9WO1S9XO1S9YO1S9ZO1O1S9[O1S9\O2S9]O3S9^!$Al/9VO2!s71UO2!$|W35O2S9_!#W~'!ty+!ss+!$C,+?Q6T!sM3!u?+9\O1S9`!tA+!t[3Z!t[3Y!s7+6}Q!&8Z$!tR4]!sS'[O2!$E3486Q85!$E{'!s:,8!s:+8!$F7&!#[4'!w?29`O1S9aO1O1!tn3a!s73X!s7,!vb19W!tl$!tU&!%#p&!%$i'!%#y'!$F=+9!u+55@!s:6:!s:2!$Gu%9!#Y6&9bQ9_!ud,t!sa,6S!#]E-!s$9!#][%!s$%!#{eH!#]s5?!#\u%KO2O4f8!#{}6!sV0B!sV&M!sV$;!#]a/GO2fM!#^112!#^15@O2!%U#+!s8$E!s`3f6!sF0DO2f=!s80I!t:5!#_G35L!%$,+!s[$CO2f<!s80H!u%63!vM>A!s^&L!uu$M!sr0F!u;47!sd2>!sV0J!u97O!%%P~!tJ$!#\=$bO2S9c!%#b>5m!%#]$!%#t,\O1S9dO2S9e!%%c~!%%c1!%'Q?5k!tt&!%'F~!%'F3Y!vW@p!vW05gO2S9f!#abd!#[G9OO6!x`H^O2S9g!#d`~!#d`4!$+~%KQ5qO3S9h!$Kw56_O3Q9g!v=|P!v=J:Q1]!#7<$i!vB~!vB7^!$Qn6[O3Q9i!v4|Q!v4JZQ9d!v4%j!yP~!yP<!tT&?O2S9k!$/6$9l!$RT6!t|'6^O1S9mO2S9nO3Q9j!#ki~!#ki4!vK'oO!#p#@R!$OBF!v`b!#nl-!vG3:!vG$O2S9pO3Q9o!y~|S!y~Mm!t_%q!y~~!y~7\!vD<79O2S9rO3Q9q!y]~!y]7!v&&s!tC&S9t!w#;T!y`~!y`'!#;548;Q8vO3Q9s!#rcj9k!#rc+9cQ!#?G,!s}`!#s\%WQ8:O3S9u!$Up,!#3g$!#t}$FQ!{o$!s4,nO3O3!$<?%8EO2S9v!t_o7;Q5rO3S9w!t_38LQ9lO3Q!t>q5^Q6eO3S9x!uw<!x>$!uw,r!uw$9!#w2z!{tAqQ5]Q9k!#6CAU!$^|>V!{~G!tTGc!wLg9f!$_NO!%CW\e!#5DC!&Io0S9y!~bJ!yJ%^!s/&9x!s/'w!s/'uQ5T!#QR+!y|+!s+/^!#@f$!$E~%QO2S9z!z4+!sm&h!#D@%z!sp$!#3b&!s$Q!$`Y~!$`Y8i3T5__x1!#{5$Ti3U!s5$7!s5$Ui3V!s5$8!s5$Vi3W!s5$!sb%Wi3X5__x20!s5$Xi3Y!s5$1!s5$Yi3Z!s5$2!s5$Zi3[!s5$3!s5$[i3\!s5$!$ah$\i3]!s5$!#|r$]i3^!s5$!td%^i3_!s5$!td%_i3`!s5$!td%`i3a!s5$!td%!&ro$!#}|5!s+$B!s+$Ci3b4__p!sv%bi3c4__p!su%c!#`:~!#`:6!%F2'>!#hZ&IfMO2S9{fD!$c$-!sM'3Q1RQ9{!#~N/!sC4>!$#B/fPQ2{fLQ1!$#q2!#iu+f>O2fN!s\1SQ2{fM!s\41Tf7!$L^$!sb'?O2fO!sb1VQ2{fN!sb7G!$$c'!sc%KO2fP!$%A0!$$&$OO2fY!$%p4!s\%LO2fQ!tA1\Q2{fP!tA3!vu,rfMO2fR!t97QO2f_!s[/!'%\'rfNO2f!$H,,!sG&MQ1TfL!st%!sk$TfF!$&$$!%;?$RfLf!%::$!sL&!$L^'!sS%EfF!sS+7HQ1TfO!v6$!sN3DfE!s{/N!s{'N!s{2!$i&,QO2S9|ffO2fgO2Q9!&R#&!#pb$S9}Q9}!uq,H!t9$fHfG!tD+RQ1TfHfIO2S9~!s5&JfK!tV'fLfM!s2+NfOO!':x0!%=L&9~fP!%<g%!s8&7R!u4$!%<y$!$j>u!s+e!$k$}3!sb$3!sb$3!sb$3!sb$3!sb$3!sb$3!sb$3!sb%\!s+$]!s+$^!s+$_!s+$`!s+$ap!$/PE!s+$b!s+$c!$l<+vQ7dQ8gQ8VQ93Q9CQ3wQ4_Q4BQ9@Q90Q8SQ8cQ7`Q7rQ27Q20Q7KQ1sQ3l!$0'0!%C\'LQ1JQ7SQ7PQ22Q7MQ1{Q7IQ1uQ3n!%:4,!$m&%fGfMf_f<fef;fkf:fqf9fwf8f}f7p+01Dp+01bp+01cp+01dp+01ep+01hp+01lp+01np+01op+027O!$'r$7i3d!$&$%!$-K$dp!$&-+!$0w$!$113!$'Y%!$+'$!$+U$!$,#$!$m,$!$,{$!$-M$!$/4$Ji3e3H5!$/a$ei3f3H6!$-C$fQ8yei3g3H6!sD%gi3h3H6!tZ%hi3i3H6!$'i$ii3j3H6!$-u$!t>$3fi3k3H6!t?%ki3l3H6!$/O$li3m3H6!$/D$mi3n3H6!$+o$ni3o3H6!$+v$o!t`'p3H5!tB%pi3q3H5!tB%q!s+$G!s+$H!s+$I!s+$!$2J%!s+$K!s+$L!s+$M!s+$N!s+$!$2#%!s+$P!s+$Q!s+$!$1j~!$1j~!$1jZ!$1de!s+$!zQ$3di3r!zn&!yG%!ti%!%Q]x!$15~!$15>8zQ8{!$^m58|Q!$0,C8~Q91Q92Q96Q97Q98Q99Q9:Q9;Q9<Q!$'[$9?Q9AQ9BQ9FQ9GQ9HQ9IQ9JQ9KQ9LQ!$$i$!$0,F!$1Ak!$0uE!$&I~!$&I~!$&I?8XQ84Q7fQ8rQ7w!$&I$Q9OQ9EQ9PQ95!$&;$9QQ4tQ!$%u,9SQ4uQ!$%W3!#GS<!&O?9!#{^'8t!#zW+1!sL'}!#zi/9b!#}S49b!#}S$87!#zE3!#z=A6U!&Of9!#xT&5K!#z9-!#zG0!#xE38u!#zf/!%C$88!t$'N!t$?O!$X\}9q!#X-A:!#`i~!#`i%!#qI8e!#czi9tQ!$Z]G!#b}a^!$YM/!#brO!&MDD!%;ha3YQ5]Q!$zD$!$z9%@O1!#_<K!#Z=Q!#Yc1^!#Y?%!#YX3e!#YX'Q5]!#Z-&UO2!#Yf9!#YFo!#VR6!#4eG!#N%&7O2f8!#T-48Bf9!#QK68O2S:0f;!#SF14!$yl$RQ8Cf:!s^2!#Oi&9O2S:1!&/c$O2Q:1Q11f6Q1B!#P9$:0Q11f8f7!#OY-!%ds%f8f9O2f:!#Ny3;!#Ny'!w8$!#Mt~!#Mt'!%9L>94Q9D!#Ky$!#K^/!#KO$!#K=4!#K#0!#Jk'23!#Jf$!#BA$!#GV$!#J[w!s+$!sD%fQ7V!s0%g!s+$h!s+$i!s+$!#J1%!s+$k!s+$l!s+$m!s+$n!s+$o!sr-p!s+$!#IX~!#IX~!#IX~!#IX~!#IXE!s+$!#IM}O!&{v$!%=&/Q3jf!%e'+f8O2O6Q1nf!%B#+f9O2O6i3s2P!wd%si3t2P!u<%t!#3H&RQ!'op$!%t1-3iO!'o</!%r:43i!#_c%O1!'oW<ei3u4H!'y]%3uQ1}f0O!&~Q$|Q1p!s3/!tZ%PQ25O!+>K,eQ1Qg01>eO6i3v2H!wA%vi3w1!{`%wi3x2S!uH%xi3y2I!#h3$yi3z2I!#hN$zf1f0O2n20!+;`&12!s/&!sF$wi3{2I!#i1${!sR+1!sR;|2I!#il$|!sR?213wo").
Qed.

  (*                       (item 3): the launch's file-system state is the image AND the working folder *)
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
    - (*             co_cwd, State.init_model copies in_cwd into m_cwd *) reflexivity.
    - (*             co_chan, State.init_model copies in_channel_reader *) reflexivity.
    - first [reflexivity | intros _; reflexivity].
    - exists rx. split; [exact RX1|]. split; [exact RX2|]. split; [exact RX3|]. exact RX4.
    - exact Hlim.   (* [comment removed for export] *)
    - reflexivity.
    - constructor.   (* [comment removed for export] *)
    - apply seps_nil.
    - unfold model_ivs_wf. rewrite M5, M6, M7. repeat split; try (intros q []).
      unfold model0. apply init_sp_ok_init_model. exact Hsp.  (* [comment removed for export] *)
    - constructor.
    - constructor.
    - (* [comment removed for export] *) rewrite u_e_sp0. reflexivity.
    - (* [comment removed for export] *) rewrite u_e_sp0. pose proof usp_lo. pose proof usp_hi. unfold CEIL, TOPMAX. lia.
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
    - constructor.   (* co_napos: no noaccess entries *)
    - intros z Hz. exact Hz.   (* co_lzsub: no lazy ranges, no maps *)
    - constructor.   (* co_lzal *)
    - constructor.   (* co_win: no maps *)
    - constructor.   (* co_mres: no maps *)
    - exact RX5.     (* co_vdso *)
    - (*            (     ) co_mbase: init_model's mmap base is the launch's mbase, valid by Hmb (Run.valid_mmap_base) *)
      rewrite ?M12. destruct Hmb as (MB1 & _). unfold MBASE_MIN. unfold mmap_base_min in MB1. lia.
  Qed.

  (* [comment removed for export] *)
  Theorem init_cfg_eq : forall apc : N, Z.of_N apc = a_entry A ->
    init_config segs apc ph sp brk0 mbase draw lim inp = cfg_of segs R0 (a_entry A) FULL0 model0.
  Proof.
    intros apc Hpc. unfold init_config, cfg_of. rewrite init_mkst. rewrite Hpc. reflexivity.
  Qed.
End Init.
