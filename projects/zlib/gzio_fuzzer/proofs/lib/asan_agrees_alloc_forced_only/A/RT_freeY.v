(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/RT_freeY.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 26 of its 304 lines of code are new or changed and 24 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_freeY.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  R_quar_defs R_qput R_qenqueue R_qenqueue_N R_qenqueue_F R_qenqueue_M R_qenqueue_MF R_asan_free R_prim_kit R_refill
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeA2
  RT_freestmt RT_freeC RT_freeD RT_freeF RT_freeG RT_freeE RT_freeH RT_freeI RT_freeJ RT_freeK RT_freeL RT_freeM RT_freeN
  RT_freeS RT_freeT RT_freeU RT_freeV RT_freeW RT_freeX
  RT_refillstmt RT_refillst RT_refillwf RT_rfkit RT_refillrun RT_count RT_refill RT_sys_stmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeY () := KReplay.lz_vm "#$/]I4ELinuxProcessSemantics?!s<23Run6config00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3AST!szi1A8RT_iface8SEGTOP_A!t$ostate9rtA!sG$wI47Corelib4Init5Logic2eq00!vvK>Riscv!sE+=machine!t7%!w0k!u2%freeY<enq_entry_stC45stdpp9bitvector;definitions;bv_unsignedK!u_+7Numbers7BinNums1N02!sD=8positive!sKI3!wrt3l_T!s{vay!xOK5State5Model00!yG83and!xYm6RT_rep6ARTM_AC:!yWr5Stage4es_nC56Stdlib6ZArith6BinInt1Z2le!yG>Z02!s`<3pow!y?G1!uNz5es_sp!tm=add!ydt7l_ACEIL!t#t6rt_wf0!#5Vtlayout_ok!v&uregs_wf!w'vive!t#w6sec!u#xquar!t#w5f!w#x9budget!t%n<R_depot_defs8!s1%!z1v3dep!w'ul_DNB!s}wSSB!#6v=t!wCx3d_n!t#x5d_tot!|Judep_inv!t#i!#E~+2rz!sym6ImageA5asegs!#4Etqbyte!s~u2ql!tzuQMAX_!#;Ft2qg!tzzG!#CN+5Lists7ListDef6Foral!#Co49Datatypes4prod!sF/!#AV5!sd>list!#Du92ex!s`>3nat!sE>6option00I!vPs4ckst00C4!#4c%!vO%4List9nth_error!wnt4r_s!#3_t2prK!v`C1K!v`y4C!xI<f!uav6p_abe!|Ou4l_SB!uA=ap!#<{ubatchI3!#RK$4base5NoDup00C!}~:3map!|s3Peano2le!s\/!xr3length!uU=sndK!}X@2!sEA1!#;rtqen!#B6w5qents!~U72InK!#4o8q01K!#5Q@!#O_z6es_new!tf9or!tfD!w~=!#8?$1!v#7;exists_lastC!tH76eq_ind!#8=75False!#8Z94True00K!sB=1!t?89!s{$_ind!sE83not!t>26Specif4sigT!t[4!sC&3sig!|D4!u<&proj!v;8=!#<9$_f!s,$!sc88!v=%_r!#9S7in_or_app!xC<!#W-+5Arith8!~A$Nat3Nat;lt_ge_casesI!sh;!uK4!#3'%t!#DVl4Exec3ev!#81ofreeG8enq_pos!t$tD6set_!#DXu4live!#;1tfram!#GRpfreeV9app_enq_g!#B3s7!#Yy$A!#kRt<cps_realiz!v1qiface4ARTM!s|k!#cp%3RTA!u|s7ast_!}&n6D!#Wl$asegs_wx!s~r;!s~%below!t%k;!{,&liftBfl_ASTA_mat_stable!#<v}fin!~Bucredit!y>s:AST_conseq!#9\73and!#C;pfreeE7artm_eq!#3^s5secst0!#gZt3sec!s{t8rt_eager!#D}9x!#BU,9micromega;ZifyClasses;rew_iff_rev!#_=;6of_nat!sqB5mkre!#@687iff_sym!t034Znat5Nat2Z7inj_iff!t3B7!t~&!sp>6inj_le!sH>9is_nonneg!#q\?1I!tZ5:ZM!te,!s~$!x6$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eK!#Gs4!#Hw,uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE!#L3=!ur$1!#X'C!tZJ1!wJ<8B!up&C!ys@CZ!sT$Checker_sou!x#?bool!#L[3!sF31!t@A=!t@0C!zo<4find".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition enq_entry_st (usp T M n : Z) (gp t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state :=
  MS (mkR (Z_to_bv 64 0x3ad58) (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 QUAR)
          (Z_to_bv 64 (T + 80)) (Z_to_bv 64 (T + 80)) (Z_to_bv 64 (T + 208)) (Z_to_bv 64 (usp + -2128))
          (Z_to_bv 64 M) (Z_to_bv 64 n) a5 a6 a7 (Z_to_bv 64 n) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (T + 208))
          (Z_to_bv 64 M) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 qenq_entry) fc None m (seg_rom asegs).

Definition mfg_post (Σ1 : rtsA) (M n : Z) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms => exists (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m5 : mem) (jf : list byte),
    ms = refill_entry_st (Z_to_bv 64 qenq_refill_ret) (Z_to_bv 64 (bv_unsigned sp + -2208 + -64)) gp t0' t1' t2'
           (Z_to_bv 64 (pc_addr (l_T (lay Σ1)) 24)) (Z_to_bv 64 (cacheT (l_T (lay Σ1)))) a4' a5' a6' a7'
           (Z_to_bv 64 M) (Z_to_bv 64 (qcacheT (l_T (lay Σ1)))) (Z_to_bv 64 (bv_unsigned sp + -2128))
           (Z_to_bv 64 n) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc (l_T (lay Σ1)) 24 m5
    /\ ARTc Σ1 m5 /\ mem_inv asegs m5 /\ wmono asegs m m5 /\ stk asegs m5 lo (bv_unsigned sp + -2208 + -64)
    /\ rt_pres (live Σ1) (frames Σ1) (bv_unsigned sp) m m5
    /\ icpt_frame m5 (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5
    /\ qput_frame m5 (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ1) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x58a18)
         (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0x589a8) (Z_to_bv 64 1)
         (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6
    /\ rw_cells asegs m5 (bv_unsigned sp + -2208 + -64)
         [CB 8 jf; C8 (Z_to_bv 64 M); C8 (Z_to_bv 64 (l_T (lay Σ1) + 208));
          C8 (Z_to_bv 64 (bv_unsigned sp + -2128)); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (l_T (lay Σ1) + 80)); C8 (Z_to_bv 64 QUAR);
          C8 (Z_to_bv 64 0x3ad58)].

Lemma miss_front_g : forall (Σ1 : rtsA) (M n : Z) (m : mem) (j0 : nat)
    (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' : word) (F : bvmap 5 word) (fc : bv 32)
    (m4 : mem) (lo : Z),
  rt_wf0 Σ1 -> 1 <= n <= 2 ^ 27 -> l_ACEIL (lay Σ1) <= lo -> lo + 0x10000 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  ARTc Σ1 m4 -> mem_inv asegs m4 -> wmono asegs m m4 -> stk asegs m4 lo (bv_unsigned sp + -2208) ->
  rt_pres (live Σ1) (frames Σ1) (bv_unsigned sp) m m4 -> icpt_frame m4 (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5 ->
  qput_frame m4 (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ1) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x58a18)
    (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0x589a8) (Z_to_bv 64 1)
    (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6 ->
  ca Σ1 24 = [] ->
  (ql Σ1 = [] \/ exists pre ents0, nth_error (r_st (pr Σ1 24)) j0 = Some CkBatch /\ ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0, ents0)]
                                   /\ length ents0 = 1021%nat) ->
  evt asegs (mfg_post Σ1 M n ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (enq_entry_st (bv_unsigned sp) (l_T (lay Σ1)) M n gp t0' t1' t2' a5' a6' a7' s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m4).
Proof.
  intros Σ1 M n m j0 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 F fc m4 lo
    HW1 Hn1 HLO HLO2 Husp ART4 MI4 WM4 ST4 RP4 ICF FR4 HCA0 Hvar0.
  set (usp := bv_unsigned sp) in *.
  pose proof (geo_of_wf0 Σ1 HW1) as HG1.
  pose proof (g_grant Σ1 HG1 (l_T (lay Σ1)) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (GT1 & GT2 & GT3 & _).
  pose proof (se_disj Σ1 HG1) as (T5 & T4 & ATP). pose proof (fk_prb Σ1 HG1) as (FP1 & FP2 & FP3 & FP4 & FP5).
  pose proof (fk_aceil Σ1 HG1) as (AC1 & AC2).
  assert (Hsp : l_ACEIL (lay Σ1) + 0x10000 <= usp) by (clear - HLO HLO2; lia).
  assert (RSP : 0 <= usp + -2208 < 2 ^ 64) by (clear - Hsp Husp AC1; unfold USTACK_TOP, SHB in *; lia).
  pose proof ART4 as (CR4 & PR4 & CA4 & CH4 & SR4 & QR4 & DR4 & FS4 & IR4 & SH4 & VIS4).
  pose proof (CA4 24 ltac:(lia)) as (PC24 & _). rewrite HCA0 in PC24. cbn [length Z.of_nat] in PC24.
  pose proof QR4 as (QT4 & _).
  eapply evt_cut.
  { unfold enq_entry_st. destruct Hvar0 as [HQL|(pre & ents0 & Hj0 & HQL & HL0)].
    - rewrite HQL in QT4.
      apply (qenq_miss_A_empty_spec (Z_to_bv 64 0x3ad58) (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) y0 y1 y2 (Z_to_bv 64 QUAR)
               (Z_to_bv 64 (l_T (lay Σ1) + 80)) y3 y4 y5 (Z_to_bv 64 n) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (l_T (lay Σ1) + 208))
               (Z_to_bv 64 M) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 y6 y7 y8 y9 F fc m4
               (l_T (lay Σ1)) (usp + -2128) M n lo _ _ QT4 PC24);
        rewrite ?(unsigned_lit (usp + -2208)) by exact RSP.
      + clear - GT1. lia.
      + clear - T5. unfold SEGTOP_A in *. lia.
      + clear - GT3 HLO. lia.
      + exact ST4.
      + clear - HLO2. lia.
      + clear - Hsp Husp. unfold USTACK_TOP in *. lia.
      + exact MI4.
    - rewrite HQL in QT4. pose proof (qwf_ql _ HW1) as QWF. rewrite HQL in QWF.
      pose proof HW1 as (_ & _ & _ & _ & (Q1 & _) & _). rewrite <- qbytes_eq, HQL in Q1.
      eapply (qenq_miss_A_full_spec (Z_to_bv 64 0x3ad58) (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) y0 y1 y2 (Z_to_bv 64 QUAR)
               (Z_to_bv 64 (l_T (lay Σ1) + 80)) y3 y4 y5 (Z_to_bv 64 n) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (l_T (lay Σ1) + 208))
               (Z_to_bv 64 M) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 y6 y7 y8 y9 F fc m4
               (l_T (lay Σ1)) (usp + -2128) M n lo _ _ (l_SB (lay Σ1)) pre
               (p_abeg (l_SB (lay Σ1)) 24 j0) ents0 HL0 QT4 QWF);
        rewrite ?(unsigned_lit (usp + -2208)) by exact RSP.
      + eapply Z.le_lt_trans; [exact Q1 | reflexivity].
      + exact PC24.
      + clear - GT1. lia.
      + clear - T5. unfold SEGTOP_A in *. lia.
      + clear - GT3 HLO. lia.
      + clear - FP2 FP4 FP5 HLO. unfold r24. lia.
      + clear - FP4 FP5 ATP. unfold r24 in *. lia.
      + clear - FP1 FP4. lia.
      + exact ST4.
      + clear - HLO2. lia.
      + clear - Hsp Husp. unfold USTACK_TOP in *. lia.
      + exact MI4. }
  intros ms P. destruct P as (z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & m5 & -> & MU5 & WM5 & MI5 & (jf & EF5) & ST5).
  rewrite (unsigned_lit (usp + -2208)) in MU5, EF5, ST5 |- * by exact RSP.
  apply evt_done.
  pose proof HW1 as (_ & _ & _ & _ & (_ & _ & HBt & _) & _). pose proof HW1 as (_ & _ & _ & _ & _ & _ & _ & Dok1 & _).
  assert (Ha : l_ACEIL (lay Σ1) <= usp + -2208 - 64) by (clear - Hsp; lia).
  exists z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, m5, jf.
  split; [reflexivity|].
  split; [exact (ARTc_stack _ (usp + -2208 - 64) (usp + -2208) HG1 Ha m4 m5 ART4 MU5 WM5 HBt Dok1)|].
  split; [exact MI5|]. split; [exact (wmono_trans asegs _ _ _ WM4 WM5)|].
  split; [replace (usp + -2208 + -64) with (usp + -2208 - 64) by ring; exact ST5|].
  split.
  { intros a Ha'. rewrite (MU5 a); [exact (RP4 a Ha')|].
    refine (kv_client Σ1 [(usp + -2208 - 64, usp + -2208)] [] [] [] usp HG1
             (sk_img _ _ _ HG1 Ha) (sk_grant _ _ _ HG1 Ha) (sk_slot _ _ _ HG1 Ha) (sk_shad_app _ _ _ HG1 Ha) (sk_secmap _ _ _ HG1 Ha) _
             ltac:(apply Forall_forall; intros; exact I) (live Σ1) _ _ Ha').
    - intros a' k' H1 H2. cbn [disjoint_from]. split; [clear - H1; lia | exact I].
    - intros p' n' Hin. pose proof HW1 as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
      destruct (V3 p' n' Hin) as [(c' & i' & Hc' & Hn' & ->)|(s & Hs & Hq & Hsn & ->)].
      + left. exists c', i'. split; [exact Hc'|]. split; [exact Hn'|]. split; [reflexivity | intros []].
      + right. destruct (In_nth_error _ _ Hs) as (k & Hk'). exists k, s. split; [exact Hk'|]. split; [exact Hq|]. split; [exact Hsn|].
        split; [reflexivity | intros []]. }
  split.
  { apply (icpt_frame_transport _ m4 m5 usp ra s0 s1 s2 s3 s4 s5 ICF MU5 WM5). cbn [disjoint_from]. split; [clear; lia | exact I]. }
  split.
  { unfold qput_frame in FR4 |- *. apply (rw_cells_transport asegs _ m4 m5 _ _ FR4 MU5 WM5). cbn [disjoint_from cells_size csize Nat.add].
    split; [clear; lia | exact I]. }
  replace (usp + -2208 + -64) with (usp + -2208 - 64) by ring. exact EF5.
Qed.

Lemma rt_eager_en : forall Σ cal jB M n, rt_eager (enq_new Σ cal jB M n) = rt_eager Σ.
Proof.
  intros Σ cal jB M n. apply rt_eager_ext; [|reflexivity | reflexivity]. intros k'.
  cbn [enq_new set_ql pop24 pr]. destruct (Z.eqb_spec k' 24) as [->|_]; [|split; reflexivity]. unfold upd_reg. cbn [r_muser r_mfa]. split; reflexivity.
Qed.

Section Stage.
Variables (Σ Σ1 : rtsA) (PMc : Model -> Prop) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' : word)
          (F : bvmap 5 word) (fc : bv 32) (m m4 : mem) (lo M n p : Z) (T : TSet).
Hypothesis DRAIN : drain_stmt.
Hypothesis FC : fixed_commit_node.
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HW1 : rt_wf0 Σ1.
Hypothesis HP : pend_e Σ1 M n.
Hypothesis HPR : pot_room Σ1.
Hypothesis EL : live Σ1 = live_remove p (live Σ).
Hypothesis EF : frames Σ1 = frames Σ.
Hypothesis ELY : lay Σ1 = lay Σ.
Hypothesis EC : credit Σ1 = credit Σ.
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLO2 : lo + 0x10000 <= bv_unsigned sp.
Hypothesis Husp : bv_unsigned sp + 16 <= USTACK_TOP.
Hypothesis ART4 : ARTc Σ1 m4.
Hypothesis MI4 : mem_inv asegs m4.
Hypothesis WM4 : wmono asegs m m4.
Hypothesis ST4 : stk asegs m4 lo (bv_unsigned sp + -2208).
Hypothesis RP4 : rt_pres (live Σ1) (frames Σ1) (bv_unsigned sp) m m4.
Hypothesis ICF : icpt_frame m4 (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5.
Hypothesis FR4 : qput_frame m4 (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ1) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x58a18)
    (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0x589a8) (Z_to_bv 64 1)
    (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6.
Hypothesis Hk : forall c', free_post RTA Σ PMc ra sp gp (Z_to_bv 64 0x602418) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c' -> rz asegs c' T.
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation entry := (enq_entry_st (bv_unsigned sp) (l_T (lay Σ1)) M n gp t0' t1' t2' a5' a6' a7' s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m4).

Lemma es_n : 1 <= n <= 2 ^ 27.
Proof using HW1 HP.
  exact (pe_n Σ1 M n HW1 (proj1 HP)).
Qed.

Lemma es_sp : l_ACEIL (lay Σ1) + 0x10000 <= usp.
Proof using ELY HLO HLO2.
  rewrite ELY. clear - HLO HLO2. lia.
Qed.

Lemma es_fin : forall Σ2 F' c2, live Σ2 = live Σ1 -> frames Σ2 = frames Σ1 -> lay Σ2 = lay Σ1 -> credit Σ2 = credit Σ1 ->
  AST SEGTOP_A (rtA_allow Σ2) (enq_post Σ2 (live Σ1) (frames Σ1) ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc lo m)
    (fun mo => ARTM_A Σ2 mo /\ PMc mo) c2 -> rz asegs c2 T.
Proof using DRAIN FDO MST EL EF ELY EC HLO HLO2 Husp Hk.
  intros Σ2 F' c2 E1 E2 E3 E4 Hc2.
  apply (fin_from_enq DRAIN Σ Σ2 PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc m lo p T c2 FDO MST
           ltac:(rewrite E1; exact EL) ltac:(rewrite E2; exact EF) ltac:(rewrite E3; exact ELY) ltac:(rewrite E4; exact EC)
           HLO HLO2 Husp); [|exact Hk].
  rewrite E1, <- EF. exact Hc2.
Qed.

Lemma es_new : forall (j0 : nat) cf,
  (ql Σ1 = [] \/ exists pre ents0, nth_error (r_st (pr Σ1 24)) j0 = Some CkBatch /\ ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0, ents0)]
                                   /\ length ents0 = 1021%nat) ->
  AST SEGTOP_A (rtA_allow Σ1) (eq entry) (fun mo => ARTM_A Σ1 mo /\ PMc mo) cf -> rz asegs cf T.
Proof using DRAIN FC FDO MST HW1 HP HPR EL EF ELY EC HLO HLO2 Husp ART4 MI4 WM4 ST4 RP4 ICF FR4 Hk.
  intros j0 cf Hvar0 Hc. pose proof es_n as Hn1. pose proof es_sp as Hsp. pose proof (geo_of_wf0 Σ1 HW1) as HG1.
  pose proof (fk_aceil Σ1 HG1) as (AC1 & AC2).
  assert (HLO1 : l_ACEIL (lay Σ1) <= lo) by (rewrite ELY; exact HLO).
  pose proof HW1 as (_ & (_ & _ & R3 & _) & _). destruct (R3 24 ltac:(lia)) as (_ & _ & CAF).
  destruct (ca Σ1 24) as [|x l] eqn:ECA.
  -
    assert (W1 : forall ms, eq entry ms -> evt asegs (mfg_post Σ1 M n ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m) ms)
      by (intros ms <-; exact (miss_front_g Σ1 M n m j0 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' F fc m4 lo
                                 HW1 Hn1 HLO1 HLO2 Husp ART4 MI4 WM4 ST4 RP4 ICF FR4 ECA Hvar0)).
    apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ1) _ _ _ (fl_ASTA_mat_stable Σ1 PMc MST) W1) Hc).
    intros c1 Hc1.
    apply AST_exI in Hc1 as [y0 Hc1]. apply AST_exI in Hc1 as [y1 Hc1]. apply AST_exI in Hc1 as [y2 Hc1]. apply AST_exI in Hc1 as [y3 Hc1].
    apply AST_exI in Hc1 as [y4 Hc1]. apply AST_exI in Hc1 as [y5 Hc1]. apply AST_exI in Hc1 as [y6 Hc1]. apply AST_exI in Hc1 as [y7 Hc1].
    apply AST_exI in Hc1 as [y8 Hc1]. apply AST_exI in Hc1 as [y9 Hc1]. apply AST_exI in Hc1 as [y10 Hc1].
    apply AST_exI in Hc1 as [m5 Hc1]. apply AST_exI in Hc1 as [jf Hc1].
    pose proof Hc1 as (_ & (_ & ART5 & MI5 & WM5 & ST5 & RP5 & ICF5 & FR5 & EF5) & _ & _).
    assert (RSP : 0 <= usp + -2208 + -64 < 2 ^ 64) by (clear - Hsp Husp AC1; unfold USTACK_TOP, SHB in *; lia).
    pose proof (pend_room_e Σ1 M n HW1 HP ECA) as HROOM.

    pose proof HW1 as (_ & (HR1 & _) & _).
    pose proof (refill_ca_len (pr Σ1 24) 24 ltac:(clear; lia) (HR1 24 ltac:(clear; lia))) as LCA.
    change (MaxCount 24 / 2) with 1 in LCA.
    pose proof (refill_wf0 Σ1 24 ltac:(clear; lia) HW1 ECA HROOM HPR) as HWb.
    pose proof HWb as (_ & (_ & _ & HR3 & _) & _). destruct (HR3 24 ltac:(clear; lia)) as (_ & _ & CAFb).
    cbn [refillΣ ca] in CAFb. rewrite Z.eqb_refl in CAFb.
    destruct (refill_ca (pr Σ1 24) 24) as [|xb [|yb lb]] eqn:ECAb; [cbn in LCA; lia | | cbn in LCA; lia].
    pose proof (proj1 (Forall_forall _ _) CAFb xb (in_eq xb [])) as (Hxb & _).
    set (jB := Z.to_nat xb).
    assert (HjB : refill_ca (pr Σ1 24) 24 = [Z.of_nat jB]) by (rewrite ECAb; unfold jB; rewrite Z2Nat.id by (clear - Hxb; lia); reflexivity).
    assert (Hc1' : AST SEGTOP_A (rtA_allow Σ1)
                     (eq (refill_entry_st (Z_to_bv 64 qenq_refill_ret) (Z_to_bv 64 (usp + -2208 + -64)) gp y0 y1 y2
                            (Z_to_bv 64 (pc_addr (l_T (lay Σ1)) 24)) (Z_to_bv 64 (cacheT (l_T (lay Σ1)))) y3 y4 y5 y6
                            (Z_to_bv 64 M) (Z_to_bv 64 (qcacheT (l_T (lay Σ1)))) (Z_to_bv 64 (usp + -2128))
                            (Z_to_bv 64 n) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 y7 y8 y9 y10 F fc (l_T (lay Σ1)) 24 m5))
                     (fun mo => ARTM_A Σ1 mo /\ PMc mo) c1).
    { eapply AST_conseq; [exact Hc1 | intros ms (E & _); symmetry; exact E | intros mo X; exact X]. }
    apply (refill_core Σ1 PMc m5 24 lo (Z_to_bv 64 qenq_refill_ret) (Z_to_bv 64 (usp + -2208 + -64)) gp
             (Z_to_bv 64 (pc_addr (l_T (lay Σ1)) 24)) (Z_to_bv 64 (cacheT (l_T (lay Σ1)))) (Z_to_bv 64 M)
             (Z_to_bv 64 (qcacheT (l_T (lay Σ1)))) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 n) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 F fc
             y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 FDO MST HW1 ART5 ltac:(clear; lia) ECA HROOM HPR MI5
             ltac:(rewrite (unsigned_lit (usp + -2208 + -64)) by exact RSP; exact ST5) HLO1
             ltac:(rewrite (unsigned_lit (usp + -2208 + -64)) by exact RSP; clear - HLO2; lia)
             ltac:(rewrite (unsigned_lit (usp + -2208 + -64)) by exact RSP; clear - Husp; unfold USTACK_TOP in *; lia) FC T c1 Hc1').
    intros c2 Hc2.
    assert (VAR : exists (jX : nat) (stX : ckst), nth_error (r_st (pr (refillΣ Σ1 24) 24)) jX = Some stX
              /\ ((jX = jB /\ stX = CkIdle /\ ql Σ1 = [])
                  \/ (stX = CkBatch /\ exists pre ents0, ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 jX, ents0)] /\ length ents0 = 1021%nat))).
    { destruct Hvar0 as [HQL|(pre & ents0 & Hj0 & HQL & HL0)].
      - exists jB, CkIdle. split; [|left; split; [reflexivity|]; split; [reflexivity | exact HQL]].
        exact (ng_jB _ [] jB HWb ltac:(cbn [refillΣ ca]; rewrite Z.eqb_refl; exact HjB)).
      - exists j0, CkBatch. split; [|right; split; [reflexivity|]; exists pre, ents0; split; [exact HQL | exact HL0]].
        exact (rfs_keep Σ1 24 ltac:(clear; lia) HW1 24 j0 _ Hj0). }
    destruct VAR as (jX & stX & HjX & HvarX).
    assert (W2 : forall ms, rf_post Σ1 24 lo (Z_to_bv 64 qenq_refill_ret) (Z_to_bv 64 (usp + -2208 + -64)) gp
                            (Z_to_bv 64 (pc_addr (l_T (lay Σ1)) 24)) (Z_to_bv 64 (cacheT (l_T (lay Σ1)))) (Z_to_bv 64 M)
                            (Z_to_bv 64 (qcacheT (l_T (lay Σ1)))) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 n) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 fc m5 ms ->
                   evt asegs (fun ms' => exists (F' : bvmap 5 word) ,
                                enq_post (enq_new (refillΣ Σ1 24) [] jB M n) (live Σ1) (frames Σ1)
                                         ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc lo m ms') ms).
    { intros ms (m6 & RET & ART6 & MI6 & WM6 & ST6 & MU6).
      destruct RET as (z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & F' & ->).
      rewrite (ret_pc_even qenq_refill_ret) by (unfold qenq_refill_ret; first [reflexivity | lia]).
      rewrite (unsigned_lit (usp + -2208 + -64)) in ST6, MU6 by exact RSP.
      eapply evt_mono; [apply (miss_enq_g Σ1 M n m jB jX stX usp HW1 HP ECA HPR Hsp HjB HjX HvarX
                                 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc m5 m6 lo jf (Z_to_bv 64 qenq_refill_ret)
                                 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 eq_refl HLO1 HLO2 Husp WM5 RP5 ICF5 FR5 EF5 ART6 MI6 WM6 ST6 MU6)|].
      intros ms' P. exists F'. exact P. }
    apply (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below _ _ _ _ (fl_ASTA_mat_stable _ PMc MST) W2) Hc2).
    intros c3 Hc3. apply AST_exI in Hc3 as [F' Hc3].
    apply (es_fin (enq_new (refillΣ Σ1 24) [] jB M n) F' c3 eq_refl eq_refl eq_refl eq_refl).
    eapply AST_conseq; [exact Hc3 | intros ms H; exact H|]. intros mo (HM & HP'). split; [|exact HP'].
    apply (artm_eq (refillΣ Σ1 24)); [reflexivity | reflexivity | exact (rt_eager_en _ [] jB M n) | exact HM].
  -
    destruct (exists_last (l := x :: l) ltac:(discriminate)) as (cal & xj & Ecal).
    pose proof (proj1 (Forall_forall _ _) CAF xj ltac:(rewrite Ecal; apply in_or_app; right; left; reflexivity)) as (Hxj & _).
    set (jB := Z.to_nat xj).
    assert (HCA : ca Σ1 24 = cal ++ [Z.of_nat jB]) by (rewrite ECA, Ecal; unfold jB; rewrite Z2Nat.id by (clear - Hxj; lia); reflexivity).
    assert (VAR : exists (jX : nat) (stX : ckst), nth_error (r_st (pr Σ1 24)) jX = Some stX
              /\ ((jX = jB /\ stX = CkIdle /\ ql Σ1 = [])
                  \/ (stX = CkBatch /\ exists pre ents0, ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 jX, ents0)] /\ length ents0 = 1021%nat))).
    { destruct Hvar0 as [HQL|(pre & ents0 & Hj0 & HQL & HL0)].
      - exists jB, CkIdle. split; [exact (ng_jB Σ1 cal jB HW1 HCA)|]. left. split; [reflexivity|]. split; [reflexivity | exact HQL].
      - exists j0, CkBatch. split; [exact Hj0|]. right. split; [reflexivity|]. exists pre, ents0. split; [exact HQL | exact HL0]. }
    destruct VAR as (jX & stX & HjX & HvarX).
    assert (W1 : forall ms, eq entry ms ->
                   evt asegs (enq_post (enq_new Σ1 cal jB M n) (live Σ1) (frames Σ1) ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m) ms)
      by (intros ms <-; exact (new_enq_g Σ1 M n m cal jB jX stX usp HW1 HP HCA HjX HvarX Hsp
                                 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' F fc m4 lo
                                 eq_refl ART4 MI4 WM4 ST4 HLO1 HLO2 Husp RP4 ICF FR4)).
    apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ1) _ _ _ (fl_ASTA_mat_stable Σ1 PMc MST) W1) Hc).
    intros c1 Hc1. apply (es_fin (enq_new Σ1 cal jB M n) F c1 eq_refl eq_refl eq_refl eq_refl).
    eapply AST_conseq; [exact Hc1 | intros ms H; exact H|]. intros mo (HM & HP'). split; [|exact HP'].
    apply (artm_eq Σ1); [reflexivity | reflexivity | exact (rt_eager_en Σ1 cal jB M n) | exact HM].
Qed.

Theorem enq_stage : forall cf, AST SEGTOP_A (rtA_allow Σ1) (eq entry) (fun mo => ARTM_A Σ1 mo /\ PMc mo) cf -> rz asegs cf T.
Proof using DRAIN FC FDO MST HW1 HP HPR EL EF ELY EC HLO HLO2 Husp ART4 MI4 WM4 ST4 RP4 ICF FR4 Hk.
  ltac2:(KReplay.run1z (kr_t_RT_freeY ()) [] "#${cp%1p%2p%3p'2g0000S10g000eS11g0029S12g003SS13p,3Σ1O1g004nS14g005HS15g006Og007mg008Wg0095S16Q!s%1g009ZS17O1!s$%S18!s,%9O1p,2spO2S1:g00:?g00;TS1;!t?'O1p,1Mp,1np,2gpp,3t0'p,3t1!s+$2'p,3a5!s+$6!s+$7'p,2s7p,2s8p,2s9p,3s10!s+$1p,3t3!s_$4!s+$!s_$t6'p,1Fp,2fcp,2m4OGS1<O2S1=g00<iS1>g00=_S1?g00>:S1@!tl%f0O2p,3PMcf0O1O2i202mopB0120f0O5g00?PQ!s\$@lS1Ag00AHS1BQ17!uM$nO2Q1Ap,1ng00AfS1CQ1B!vP$!vH$S1DQ1Bg00BCS1EQ1E!sA$E!sD+F!vm&2O2O2g00BhQ!t2$DES1Gg00DbS1HQ!vi/S1I!t0'!s%>9!wm'!s$1S1JO2Q1:!uj$HW1g00F!t&+!u\%GS!t=2K!s>%HnS1L!sQ1JGS1M!s91K`S1N!s91M8S1O!s91NQ!s61Oh!s61QCg00RaS1P!zr-T6!tg0g00UM!s80Q1IO4!sg%VdS1QQ!v`$W@Q!sm,O1Q1DO2Q1CQ!w_$Q!{'$2O2Q1?Q!sX'XY!sX2BQ!x%&!s%2!{r-R!s/'SO1!t-06!x_'6!sV-!tB%g00Z4!t90!xu%O2O2S1TO2S1UO2S1VO2S1WO2S1Xg00[MS1Yg00\`S1Zf5p,1TO3f0Q1KQ1X!u=$!wl-WQ1YQ1Zf9!sM,!sD1?Q!x0/V!sU&=!sU,!sD1?Q!xL/U!sU&A!sU,!sD1?Q!xh/T!sU&E!sU,!y-/!{_%^7S1[g00_OS1\!wK/Gg00`cQ1J!v=%]!sX%Q!sS$b;S1^!sS3cO!sS+_!y+%dgS1`g00eHS1ag00ehS1bg00fFS1cQ1aQ1bQ1bO2S1dO1S1eO2S1fQ1fg00ffS1gg00g@S1hQ1h!tL$4g00g_S1ig00hAS1j!zT$iYS1kQ1jg00j7S1lg00kMS1m!tn%!y'-!~Z&S1nO2O1S1of0O3g00la!sd%mCO2S1pO3S1qQ14Q!tz$n[S1r!tw$ef1!sU$o8S1sg010P!}o2tQ1nf0O3S1uO3O2i211ipB0121O2i221b!s3$2S1vg011fS1wg012CS1xQ!wA,Q!vw-3S1yO3S1z!vm$13ZS1{!td$13oS1|Q1f!tg$!tm&O2Q1yO4S1}O2S1~!vP$`Q!vo&14KS20g014eS21Q1dg015E!uN&0O3O2g015bS22Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%;g016AS23!#S6,!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$@S24O2!#b~%25Q1yO3S26!#az&dg016`!#bv&g0189S27!#c-+!sN${Q1bQ1|Q1d!#bt,bO2Q!sP-4O2!s=$h!#gt&!#r6$f1O2Q1Af!#f+$R!#m9&4Q1iQ1jO1Q1kQ1jQ1lQ!#fU&f2O2!s^$3Q1p!tO&4Q1bf3Q1nO3g019PS28!t;$sQ!#eq$2O3Q1}O3O2pB1000!s++121i231c!s1$3O2O2S29O2S2:O2S2;O2S2<O2S2=!#jr+I!#jr$!si%f0Q1]Q2=!tT$_Q2<!sN,M!sN3!sE%?Q1zQ2;!sN,Q!sN3!sE%?Q1~Q2:!sN,U!sN3!sE%?Q26Q29!sN,Y!sN2!sE,!#h8,cQ1x!x=$9gS2>!s6'f0!wB&!s5%!sX-f0O3S2?!s@%Q2!#h-'vQ1wQ1xf!#i30O3!sF&25!sF&2!sF4!tz$b!tz%i242Q5!wJ$4i252QB!s2$5i263EQL!s3$6f1!ti9g01:AS2@!s>$O3S2A!tk2Q!sB&!#j~02B!tt/2B!yP$:aS2CQ23fag01<?S2DQ2AQ1g!tE$fO1S2EQ2E!s7$e!s%$?!zi6oQ23!z[2!u'4!th$ff1g01<YS2F!#kp$=9S2G!#k`$!zz+!ss$f0O4!u=$!tR$HO3!vb%4Q1hQ21Q1d!x$$24O3S2IO2O2i275ents0!~7$7O2i283pre!s5$8O2f2O3f`O4!s6$!s+%5!s+$6Q1x!t~,!u182F!x`$f0!xW-!w2,!sC$2!}U%!y%?!sP&3!}R%!sP0g01=Y!sI,4f3O3S2J!t]/2JQ!x`-Kg01>9S2L!sF,!s`$5f4O3!u9,cQ1xp-0f0g01>US2Mg01?2i291ln1011290002!s%$!s#$i2:1!vP%:g01?N!tA'f0O6Q!sd%jQ2Mf0O2i2;2H0pB212;i2<1H!s]$<g01@IQ2KO1e!uM$@bS2N!t_1!{#$A?S2O!w@$x!u\0!u<$6f5O3!|v+!s:%0!uu/PO3S2QO3i2=1a!tG$=O2i2>2l'!s4$>O2Q!tE5Q!t@=7f6O3Q2QO3!st'!sn%!}l&g!#yL+!sqD9f8!sq2!sS>:f9!u`+2Q2PO3!s]'!tH&k!tH,x!#y<&e!sn5=f<!sn+5!sn&!sh&o!#5t'12:f0!sh;@f?!sh+8!s:%Q!}Q'!{a$4!wG,!zq&A[S2R!{u9Af@O3S2S!#401TO3!{x$8Q1ff0!sX0CfB!|O6vf1O1S2U!#8&$i2?1x!u?$?!s7%!ss;BfA!ss2S2VO3Q!so'!sj%!u1,2V!#95&g01B6S2W!s?'TO3f>!v#,2f1O4S2Xg01BXS2Y!yy,!vW$9!vW'X!zl/ZO3S2[!w6,8!u,$!sy'3f2O4S2\!si&0!u,2]!y#&9g01C6S2^!t-$[!sL-!t<$D!s}$!tH%[O3!s4,!st/Q!sd$f9Q2ZQ!u:$CTS2_!sR+!zJ$!sm,ZO3Q2D!y@$!s7%X!sE0!uV'Q2>!s9%O2!y0$5O3O5Q2Sf0O6O6Q1gQ!$$c+!$#Q%!#}]'Q2\O3Q!$#%$!u\$1O2!sXC!vV'4f3O4!sd2!{Y&t!|C,!slC6f5!sl-!#:}9!#BY,!sm:7f6!sm%!#B^&!#>2-x!t],!t&63!t&C:f9!t&14!t&$!z;-!{[%JfIO3S2`!zR,!~B+!|,'fC!sR$!z<,!s{,6O3f;O4Q!#<Z$S2a!z6'S2bQ!{O4B!#3$2;f:!#3$0Q!s]&!#Ej,5O3S2c!s9$4!sv2C!sv30!t[%!sv/aO3i2@2b!#=x$@Q!#CL+!tc0!uS-2c!td%!uI&dO2f;!#:i$`f9O6!#Ct-HO6!td0!#>;,dO3Q!#5>'!#=c1KfJO3S2e!}k2f!#5><MfL!#5>425!#5>$g!#4M-!#59@LfK!#593hO3Q!sj1!#Cv,h!#59&Q!#54$25Q2fO3fG!w;,<f;O4S2i!x^5!wf+i!#5/-jO3S2k!#5/:=f<O4Q!#4o+!#4+$Q2k!#4j/i!#4j,iQ2k!#3j+i!#4j6CQ2j!sO$!#4e'ifC!sZ/2j!#4e/iQ2i!sE0!#4e2i!#4e0ef:O6O6!v<$iO1g01Cn!#EG%<O2S2lQ24O2g01DVS2mg01E0S2nQ!s>&Q20Q24Q2lO2O2Q2mQ2!sc'=O2S2o!sK0oO2!#3#$p+01@!#3&'!sY+>O2S2p!sY%15!uG$5Q1<!#K_$qQ2L!s6%Q15g01EHS2rQ1Zg01F[S2sg01H5S2t!v_%!x4&J!~\<=O!#>:$d!|S&d!sJ'b!$GD&!}D&d!xh%uO3!|g+O2S2vg01IMS2w!ww'g01JcS2x!s6'p,2rap,2sp!$H5%2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6!$H4?!$Gt+lop,1mOFS2yf0O3i2A2ms!z/$Ag01L!$9k%!$IZ+1mfIf<fAQ1:!$E=$p,2HPf6f8f2!wO&!txp!$JmF!$JRF!ua$!zs$b!$GJ%4ART4p,3MI4p,3WM4p,3ST4Q2Yg01MVS2zQ1;p,2ΣO1Q2zQ1AQ1Hf0!wR$lo!#;y%9p,3HLO!$=4,p,3ELYO6p,4HL!t6$Huspp,3RP4p,3ICFp,3FR4Off1f0O6!#In$!w8%Q15Q2qQ!zH$Q2sQ!z>2I!z><<O3S2{!zA&AQ!yv2Q!yn,Q!yi~!yi5|f1!#64&pB1!yi%O1Q1ZQ11Q12Q!$Qn+Q1=Q1>!$?b$PNS2}g01QdS2~!sG%f0O3!$O0-!vM$0S30O4!sq5!vW5H!vW<;O3S3!sM%df@!vW~!vWP32Q30O4p,1Tp+01Bg01S7!vU$2g01TOg01Ug!v\230Q32g01WB!}i'3PMcp,3MSTO3f0O:p+01AQ10!vP6|Q3!$Rp%1XiQ2vp,1Ff1!|=$eQ2wQ2vO1O2!#>q&!#M]$hO2!v5$!sC-!|A$!sS/bg01ZG!s8&g01[_!tH%!s8$Q2yQ2yQ30!xh%Q1@!w~3K!w~<>!#6o'C!w{3S33!$UO2!yE%f1f0!|p$sQ33!xI~!xI=f0OGf0!~P1>!wA%1Q1?Q2}Q!{X+1!{X+!xO$!v=7M!v=<@!v=+E!v=3f2!v:+2O1O2f0!tE03!tE+4O1g01]:S34!tJ6P!tJ<C!tJ+H!wa55f5!tM+5!t/%U!s~&35f5!y[+!wW'!z3'g01^n!sV$`G!sB2bg01a!$P]+2f1O7f0O4i2B3HP!#Ww$Bi2C2HM!s2$Cf1f0O2n200100001012!s/$0!w`/0O:O8i2D3Hc1!s7$Di2E2!s2&EO8i2F2W1pB212Fi2G2HL!s@$G!x9$!#@0%pO2Q2Cf!}/&2_!#aQ%!#aIG!#W7$!#aHF!#I+3{!#Vl$!#a'&!#`n$!tl$7!s-&8S36!}F$c6S37Q2EQ36fGQ37!taA;!taJ!#6m331!ta=f?Q34!t=8:!t=JG!zI<:O3f?!tG-S38!sp$!#d2&?O2S39!#d5$3:O2f6Q34Q38Q3:f4g01cPQ3:!#Pg$g01d;S3;Q39O1S3<!$\$&6Q1S!#o}%3=O3g01d[S3>Q1h!t[$4Q1hO1Q3;!sl%O1!#TJ$g01e@!#Qh%3;!~@$3;f0O1!#Q~%h!#d\$g01e]!zm%O3i2H1y!vR$!#ab$?Q39Q3<!#@b%3<O2S3?Q24Q3=!s:'=O2S3@O<g01f@S3A!zW&39O2Q1AQ3=!s]&BQ!u$+20!t{$Ag01fgS3C!sw&3@!t<&3?O<!x;$3BQ!sw&!vi$@O2S3D!#H<%AQ3;Q3DO1S3E!tT&F!t15Q3CQ3DQ3E!t}'EO2!t=+O<f4O4Q3Fg01gI!t3&AO2S3GO1!tn%gnS3H!t8$G!$`#$bQ2@g01hLS3IO1Q1cQ3IO1g01i8Q1bf!#9y$iV!wN$g01j4S3Jg01jXS3K!s;'kCS3Lg01kbS3MQ3Mg01lBS3Ng01lbS3OQ!sQ&Q3LQ!sG$Q!sB$mFS3P!y=%n1!xh$7O2S3Qg01nTS3Rg01o;!wZ,SO4g01o^S3TO7g020>S3UQ3MO1Q3J!t17Q!tH9Q!tC$Q3SQ3RQ3QO4Q3TO7Q!sr+!s[@Qg020`Q3S!s]&O8O8g021G!s[,NO2g021if0f2Q2>g022[S3Vg023;S3W!#r[$!s6%[f0f2O2Q3WO3dg024!}D$3Hf1O3O4i2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x!#6l$L!vn$Af0!v[$!zw%!#xT$4Q1bf2Q3=!#E<,!#EB&Lf!y}$!yO%CO2O1f2f3O3i2M7__arith!t:$Mi2N4cstr!s4$Ni2O3HL!#k_$O!s+%O4!s$+3p+01@!#ol%Gf0O1n211!#94%2!s/$!s'$i2P1o!sd$Pi2Q3HL5!s3$Qi2R3HQL!s3$Ri2S3E!#Z,%Si2T3Hj!s3%T!#:@10!#:@2i2U2!sR&U!sR+1!sR,12?!sR$212:i2V3Eql!sS$Vi2W4ent!#OG$W!s+$@!sg%i2X1pi2Y1z!tE$12X!sq'Y129!#3w$!sP'Z1s!sK&Z!t>+12:!sK$Z!#9W$!u8-!sL1Z!td$!sL%!#sM/!s+$!t7%2!sd&!#pq%102!se%2129f0f<f4O3!sm$6!s+$9i2[3_H7!sb$[i2\3_H!su%\!t5%!t['!wp&!#>/3i2]3_H!tV%]!vn2!#>\85!syE^3_H!uW%^!syCi2_3_H!#[,$_!sSC!x^7!ss1`3_H!#<K$`!sSEa3_H!|u%a!sSEb3_H!s3%b!sSEc2_!#:G$c!sR?2!sR$d3Hs!~h%di2e3Hn!#B8$ei2f2Hc!sl$fi2g2cf!s2$go").
Qed.

End Stage.
