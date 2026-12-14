(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/A/RT_malsec_B.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 30 of its 424 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_malsec_B.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs R_sizeclass R_cache_defs R_prim_defs R_glue_defs
  R_thread R_m2s R_poison R_sec_defs R_mmapordie R_mmapfixed R_mapordie R_secalloc R_secalloc_p4 R_secalloc_B0
  R_secalloc_B R_secalloc_B1 R_secalloc_B2 R_comballoc2 R_asan_defs R_allocate1 RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep
  RT_freelift RT_geo0 RT_fkit RT_icfacts RT_maltail RT_malcore_stmt RT_sys_stmt RT_vis RT_malsec_state RT_malsec_front
  RT_malsec_front2 RT_malsec_rev RT_malsec_pre.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_malsec_B () := KReplay.lz_vm "#$jTI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A;RT_malsec_B2SB6bfactsC9!t+g3Lib5Frame5munch!u&z4W_1sC56Stdlib6ZArith6BinInt1Z3add!w}>Z03!wXG1!v0twmono!s|m6ImageA5aseg!x,n3Mem7mem_inv!uys3stk!y%z:smid_!{1%!|7zsb_geo!}_25Logic3and00!zP<2lt!zO@2!w/i1A;R_!sH$defs7needed2!u#82eq00I!tb?!uD=6modulo!uH@1!v&>e!}p=pow!v%k:R_sec!v$$6sa_msz!t$k8RT_state4s!s|w5l_PAB!s}t3lay!s{k5R_m2s>kHighShadowEnd!t'k6!sx%3SH!u{u7l_ACEIL!t#oiface8SEGTOP_A!w~v_T!yzwTCX!#8,l4Exec3evt!#>/zsmid!#<%mMState2MS!#;$smkRC!#E+?7Z_to_b!#<Ji1A<R_comb!s@$2>!s1+_retS!yNm_thread3tpA!#:Jmsizeclass7rz!s3$!v3oache_defs4INST!#9j<opp!ypt6ret_pcK!#IKB!#>7i6Common8PropExec7seg_rom!}Dz;sb_shad_geo!#8Dq4shad!wr=div!sC=sub!t\lLayout@K_HIGH_SHADOW_hi!t-lRT_rep5ART!#9%piface7aclient!#9,s4live!s|t6frames!#65@;bv_unsigned!wLr7vis_rep!}d<4list02!#TQ;4prod00!tek?!||,!#>@$shw!w;t9rtA!sG$w!#5Sl4Step8rw_cellsI!s~l5Cells4cell00K!s}x!#Kv<3b2z!#;9v<from_primary!z9B!#W2i1A:!yq%tail8af!wn%!t&v9trc!t'&4!vu&9micromega9SatDivModCZ_div_nonneg!s,&!sWCmod!sW2!x#;>pow_pos!sN&!#Re74True!#RI=:pow!sf+!tg4:ZM!s1';!s_%!v]$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!yc<3nat!sEC1!u2N1I!zuA!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!#eC-!v=8!smJ5!t_E7!vgF5!x:<8B!sJ&!sH6!{g-CZ!sT$Checker_soundK!#_H:!|/>bool!#mt-!sF81!tZA=!tZ0!sR6!{y&4fin!#SDm!#RH$B!#=~&_transport!u~83and!v#4!vA&or!#bE>of_nat!uM6;ZifyClasses;rew_iff_rev!sQB8or_morph!sNB5mkrelC!u$78!t8%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#7}?!#5iF6!sJF3!uoCeq_iffK!#<[<!#pfs=disjoint_fromK!#Hs@!tLoCells:!{j%size!yH9eq_ind_rC3!#LM$7tactics<f_equal_help!#53D4!#5}H!uVn!#Wq%<!#N4&_lit!uY8!xb$!#3gn4Exec8evt_!#v0l!#][,:frame_pos!#S$k!#_k/D!#_k+big_B_specI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine!#Ns$!#qi-!#9a/x!#9A3!s@,1!#[Ly3W_!~&t;munch!#9H$!t&s<!t&%weaken!#O8l!v2,9sub_fp_o!#5U,5Lists7ListDef6Forall!#a,j!#hE,iv!#:1+!tB%4List2InC!#8f;fst!sC=s!#@e:or01!s@<2!upC!yHt6!w;%!zGtwmono!zGo1A;R_glu!#hb%shdr!wD<6lengthI!#5Pk!#rU&secst!#]@l!#tS+sec!#Z7x5C!yh;repeat!wcw8sec_cor!#cqk!$#r,7sec_pad!t%v!u,$junk!{sm3Arr6u64arr!wN<first!#3m23Nat3add!s\;3map!zDt4s_mb!#5%<a!#rGj!#ey4!xD$new!zLw<i!xP$chunk!#4:w:!t/%nre!t,x;!t,%mutex!#3&x4!w=~sorte!}dw!v5&bylog!t,v=i_gstat!sM%!#NtA7!#SK%!#IU77iff_sym!#TW24Znat5Nat2Z7inj!sf$!sI=9i!#e_&!~Uoframe9stk_wmono!#M:C!#dQ%4!#N-=3Po!#@5o3Arr@!#6A$!#Xx+!#n+<mul!#OsD5!tmm!#OL%;!$$?$_even!$A6|1_s!#z3t8!#4kr=!|T$!s?%B1@!s2-!#PBm3Lib5RzCPS5nretA!w;z7eff_pab!yGt5MSsvc!#4gmmapordie9mfi0_r!$KZk1A;R_mmapfixed=mmap_!x@$_pc!yHy5sb1_W!u4w9mfi!#5J$!#9$u5GSTAT!t#v3SEC!v+nprim!s~$9mm_g!#zao!x617sb1_mid!$Ov}obj!w7v4g!s~y6sapar!#5Wm4Exec7evt_cut!x3wp4=!s2,!#`~m!y?025sb2!~Om!t&6KK!#atI5State=SyscallEffect01I!sdP7MemCopy!#U}l!uH1!#<?,2_spec!|n~epi!#BI;7div_po!$a><6to_na!{Un3Arr3up!#3Wz=stk_hdr_zeros!#aE6=!#Y&$_!#\M$!sH79app_nil_l!umq:upd!tE&".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Lemma firstn_upd_last : forall {X} (ws : list X) k x, (k < length ws)%nat -> firstn (S k) (upd ws k x) = firstn k ws ++ [x].
Proof.
  intros X ws. induction ws as [|w ws IH]; intros k x Hk; cbn in Hk; [lia|].
  destruct k as [|k]; [reflexivity|]. cbn [upd firstn app]. f_equal. apply IH. lia.
Qed.

Lemma sub_fp_of : forall (W W' : list ivl), Forall (fun p => exists q, In q W' /\ fst q <= fst p /\ snd p <= snd q) W -> sub_fp W W'.
Proof.
  intros W W' H x Hx. induction W as [|[lo hi] W IH]; [exact I|]. apply Forall_cons_iff in H as [(q & Hq & H1 & H2) H].
  cbn [outside]. split; [|exact (IH H)]. intros Hy. destruct q as [ql qh]. cbn [fst snd] in *.
  exact (not_outside W' ql qh x Hq ltac:(lia) Hx).
Qed.

Ltac in_pick := first [ left; reflexivity | right; in_pick ].

Ltac sfp_piece := match goal with |- exists q, In q ?W' /\ _ =>
  let rec go l := match l with
    | ?q :: ?l' => first [ exists q; split; [in_pick | cbn [fst snd]; lia] | go l' ]
    end in go W' end.
Ltac sfp := apply sub_fp_of; repeat (apply Forall_cons; [sfp_piece|]); apply Forall_nil.

Lemma dsj_hi : forall (W : list ivl) a k, Forall (fun p => snd p <= a) W -> disjoint_from W a k.
Proof.
  induction W as [|[x y] W IH]; intros a k H; [exact I|]. apply Forall_cons_iff in H as [H1 H]. cbn [fst snd] in H1.
  cbn [disjoint_from]. split; [right; lia | exact (IH a k H)].
Qed.
Ltac dsj_hi_tac := apply dsj_hi; repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil.

Lemma rw_C8_of_stk : forall (m : mem) lo hi a, stk asegs m lo hi -> lo <= a -> a + 8 <= hi -> exists w, rw_cells asegs m a [C8 w].
Proof.
  intros m lo hi a S H1 H2. destruct (stk_split asegs m lo a hi S ltac:(lia)) as [_ S2].
  destruct (stk_split asegs m a (a + 8) hi S2 ltac:(lia)) as [S3 _].
  destruct (stk_CB m a 8 S3 ltac:(lia)) as (bs & Hb). destruct (word_of_stk m a (a + 8) a S3 ltac:(lia) ltac:(lia)) as (v & Hv).
  exists v. split; [exact Hv | exact (proj2 Hb)].
Qed.

Lemma sb_div8 : forall a b, a mod 8 = 0 -> b mod 8 = 0 -> (a + b) / 8 = a / 8 + b / 8 /\ (a - b) / 8 = a / 8 - b / 8.
Proof.
  intros a b Ha Hb. apply Z.mod_divide in Ha, Hb; try lia. destruct Ha as [x ->]. destruct Hb as [y ->].
  replace (x * 8 + y * 8) with ((x + y) * 8) by ring. replace (x * 8 - y * 8) with ((x - y) * 8) by ring.
  rewrite !Z.div_mul by lia. lia.
Qed.

Lemma pg_dn_ge : forall x y, x mod 4096 = 0 -> 0 <= x <= y -> x <= pg_dn y.
Proof.
  intros x y Hx Hy. unfold pg_dn. pose proof (Z.div_le_mono x y 4096 ltac:(lia) ltac:(lia)) as D.
  pose proof (Z.div_mod x 4096 ltac:(lia)) as E. rewrite Hx in E. lia.
Qed.

Lemma stk_of_present : forall (m : mem) lo hi, 0 <= lo -> hi <= 2 ^ 64 ->
  (forall a, lo <= a < hi -> shreg a /\ m (Z_to_bv 64 a) <> None) -> stk asegs m lo hi.
Proof.
  intros m lo hi H0 H1 H. split; [exact H0|]. split; [exact H1|]. intros a Ha. destruct (H a Ha) as (Hs & Hp).
  assert (Ea : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  assert (Hs' : shreg (bv_unsigned (wa a))) by (rewrite Ea; exact Hs).
  rewrite (wview_shreg m (wa a) Hs'). split; [exact Hp|]. unfold mrd. unfold wa in *.
  destruct (m (Z_to_bv 64 a)) as [b|]; [exists b; reflexivity | congruence].
Qed.

Section SB.
Variables (Σ : rtsA) (mX : mem) (B : Z) (gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A : word)
          (F : bvmap 5 word) (fc : bv 32) (n lo P : Z) (tr : list Z) (tb : list word) (j0 : list byte).
Hypothesis Hn : 64512 < n <= 0x8000000.
Hypothesis HA : ART_A Σ mX.
Hypothesis LOW : l_ACEIL (lay Σ) <= lo.
Hypothesis LOR : lo + 0x1000 <= B + -144.
Hypothesis SPT : B + 2144 <= USTACK_TOP.
Hypothesis HG : sgrant_ok Σ P (smsz n).
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation TCX := (l_TCX (lay Σ)).
#[local] Notation PAB := (l_PAB (lay Σ)).
#[local] Notation msz := (smsz n).
#[local] Notation SZ := (needed2 n).
#[local] Notation k := (Z.of_nat (length (sec Σ))).

Lemma sb_geo :
  65536 < SZ /\ SZ mod 8 = 0 /\ SZ + 16384 <= 2 ^ 47 /\ sa_msz SZ = msz /\ P mod 4096 = 0 /\ PAB mod 4096 = 0
  /\ kHighShadowEnd + 8 <= lo /\ 2 ^ 44 + SHB + 8 <= l_ACEIL L /\ l_ACEIL L <= 2 ^ 47 /\ B + 2144 <= 2 ^ 47
  /\ SEGTOP_A <= P /\ P + msz <= l_ACEIL L /\ 72704 <= msz /\ msz mod 4096 = 0 /\ msz <= 0x8004000
  /\ 0 < T /\ T + 4096 <= l_ACEIL L /\ SEGTOP_A <= TCX /\ TCX + 0x10000 <= l_ACEIL L
  /\ SEGTOP_A <= PAB /\ PAB + 0x800000 <= l_ACEIL L.
Proof using Hn HA LOW LOR SPT HG.
  pose proof (msec_size n Hn) as (K1 & K2 & K3 & _).
  pose proof (smsz_sa n Hn) as (E1 & _ & _).
  pose proof (rv_map Σ mX P n HA HG Hn) as (M1 & M2 & M3 & _ & M5 & M6 & M7 & M8 & M9).
  pose proof (geo_grant Σ mX HA T 4096 ltac:(unfold startup_grants; do 2 right; left; reflexivity)) as (T1 & _ & T3 & _ & T5).
  pose proof (geo_grant Σ mX HA TCX 0x10000 ltac:(unfold startup_grants; do 3 right; left; reflexivity)) as (X1 & _ & X3 & _ & X5).
  pose proof (geo_grant Σ mX HA PAB 0x800000 ltac:(unfold startup_grants; right; left; reflexivity)) as (A1 & A2 & A3 & _ & A5).
  pose proof (g_aceil Σ (geo_of_ART Σ mX HA)) as (Y1 & Y2 & Y3).
  assert (X5' : SEGTOP_A <= TCX) by (clear - X1 X5; unfold SEGTOP_A in *; destruct X5; lia).
  assert (A5' : SEGTOP_A <= PAB) by (clear - A1 A5; unfold SEGTOP_A in *; destruct A5; lia).
  clear T5 X5 A5.
  split; [exact K1|]. split; [exact K2|]. split; [clear - Hn K3; lia|]. split; [symmetry; exact E1|]. split; [exact M2|].
  split; [exact A2|].
  split; [clear - LOW Y3; unfold kHighShadowEnd, SHB in *; lia|]. split; [clear - Y3; unfold SHB in *; lia|]. split; [exact Y2|].
  split; [clear - SPT; unfold USTACK_TOP in *; lia|].
  split; [exact M5|]. split; [exact M3|]. split; [exact M6|]. split; [exact M7|]. split; [exact M8|].
  split; [exact T1|]. split; [exact T3|]. split; [exact X5'|]. split; [exact X3|]. split; [exact A5' | exact A3].
Qed.

Lemma sb_obj :
  gobj P (sa_msz SZ) lo /\ gobj T 4096 lo /\ gobj TCX 0xa0 lo /\ gobj PAB 0x800000 lo
  /\ sapart P (sa_msz SZ) T 4096 /\ sapart P (sa_msz SZ) TCX 0xa0 /\ sapart T 4096 TCX 0xa0
  /\ sapart P (sa_msz SZ) PAB 0x800000 /\ sapart T 4096 PAB 0x800000.
Proof using Hn HA LOW LOR SPT HG.
  pose proof (smsz_sa n Hn) as (E1 & _ & _).
  pose proof (rv_map Σ mX P n HA HG Hn) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9).
  pose proof (rv_grant_apart Σ mX P n HA HG) as GA.
  pose proof (geo_grant Σ mX HA T 4096 ltac:(unfold startup_grants; do 2 right; left; reflexivity)) as (T1 & T2 & T3 & T4 & T5).
  pose proof (geo_grant Σ mX HA TCX 0x10000 ltac:(unfold startup_grants; do 3 right; left; reflexivity)) as (X1 & X2 & X3 & X4 & X5).
  pose proof (geo_grant Σ mX HA PAB 0x800000 ltac:(unfold startup_grants; right; left; reflexivity)) as (A1 & A2 & A3 & A4 & A5).
  pose proof (GA T 4096 ltac:(unfold startup_grants; do 2 right; left; reflexivity)) as PT.
  pose proof (GA TCX 0x10000 ltac:(unfold startup_grants; do 3 right; left; reflexivity)) as PX.
  pose proof (GA PAB 0x800000 ltac:(unfold startup_grants; right; left; reflexivity)) as PA.
  pose proof (geo_apart Σ mX HA 2 3 _ _ ltac:(lia) eq_refl eq_refl) as TX. pose proof (geo_apart Σ mX HA 1 2 _ _ ltac:(lia) eq_refl eq_refl) as AT.
  cbn [fst snd] in TX, AT. clear GA.
  rewrite <- E1.
  unfold gobj, sapart, img_hull_lo, img_hull_hi, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in *.
  unfold apart in PT, PX, PA, TX, AT.
  split; [split; [clear - M1; lia|]; split; [clear - M3 LOW; lia|]; split; [clear - M4; lia | clear - M5; lia]|].
  split; [split; [clear - T1; lia|]; split; [clear - T3 LOW; lia|]; split; [clear - T4; destruct T4; lia | clear - T5; destruct T5; lia]|].
  split; [split; [clear - X1; lia|]; split; [clear - X3 LOW; lia|]; split; [clear - X4; destruct X4; lia | clear - X5; destruct X5; lia]|].
  split; [split; [clear - A1; lia|]; split; [clear - A3 LOW; lia|]; split; [clear - A4; destruct A4; lia | clear - A5; destruct A5; lia]|].
  split; [clear - PT; lia|]. split; [clear - PX; destruct PX; lia|]. split; [clear - TX; destruct TX; lia|].
  split; [clear - PA; lia | clear - AT; destruct AT; lia].
Qed.

Lemma sb_shad_stk : forall (m : mem), vis_rep L (shw P n :: rtA_allow Σ) m -> stk asegs m (shad P) (shad (P + msz)).
Proof using Hn HA LOW LOR SPT HG.
  intros m HV. pose proof (rv_shad Σ mX P n HA HG Hn) as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  pose proof (rv_map Σ mX P n HA HG Hn) as (M1 & M2 & M3 & _ & M5 & M6 & M7 & M8 & M9).
  pose proof (fk_aceil Σ (geo_of_ART Σ mX HA)) as (Y1 & Y2).
  pose proof HG as (_ & Hap).
  assert (Hp : P + msz <= pg_dn (l_ACEIL L)) by (apply pg_dn_ge; [rewrite Z.add_mod, M2, M7 by lia; reflexivity | lia]).
  pose proof (fk_shad_mono _ _ Hp) as Hsp.
  apply stk_of_present; [unfold SHB in *; lia | unfold K_HIGH_SHADOW_hi in *; lia|]. intros a Ha.
  assert (Hs : shreg a).
  { clear - Ha S5 S6 S7. unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *. destruct S7; lia. }
  split; [exact Hs|].
  assert (Ea : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; clear - Hs; unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs; lia).
  unfold vis_rep in HV. apply HV.
  - rewrite Ea. exact Hs.
  - rewrite page_base_eq, Ea. pose proof (pg_dn_facts a ltac:(unfold SHB in *; lia)) as (D1 & D2 & D3).
    destruct (page_meet (pg_dn a) a (a + 1) (shad P) (shad (P + msz)) D2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (Q1 & Q2).
    apply (allowed_of_window _ (pg_dn (shad P)) (pg_up (shad (P + msz))) (pg_dn a)); [left; reflexivity | exact Q1 | exact Q2|].
    unfold K_HIGH_SHADOW_hi in *. lia.
  - rewrite Ea. lia.
  - intros e He. rewrite Ea.
    pose proof (proj1 (Forall_forall _ _) Hap e ltac:(unfold rt_maps; apply in_or_app; right; exact He)) as X. unfold apart in X.
    pose proof (bv_unsigned_in_range 64 (fst e)) as R1. pose proof (bv_unsigned_in_range 64 (snd e)) as R2.
    unfold bv_modulus in R1, R2. cbn [Z.of_N] in R1, R2.
    destruct X as [X|X].
    + pose proof (fk_shad_mono _ _ X). lia.
    + pose proof (fk_shad_mono _ _ X). lia.
Qed.

Lemma sb_cells : forall (mA : mem), ART_A Σ mA ->
  ps_cells mA /\ thread_cells TCX T mA /\ exists mm md, rw_cells asegs mA (T + 2872) [C8 mm; C8 md].
Proof.
  (* plain proof (the replayed one took apart 1.3.1's consts_rep shape): ps_cells / thread_cells
     are consts_rep's; the two words at T + 2872 are carved out of icells_rep's stk window (T + 2768, T + 3168) as a
     16-byte blob and read back as two C8 cells (R_depot_defs.dep_le8_of_bytes) *)
  intros mA HAm.
  pose proof (ART_consts Σ mA HAm) as C. unfold consts_rep in C.
  destruct C as (_ & _ & THC & _ & PSC & _ & _ & IC).
  split; [exact PSC | split; [exact THC |]].
  unfold icells_rep in IC.
  assert (St : stk asegs mA (T + 2768) (T + 3168)).
  { let rec sp H := match type of H with
                    | _ /\ _ => let A := fresh "IC" in let B := fresh "IC" in destruct H as [A B]; sp A; sp B
                    | _ => idtac
                    end in sp IC.
    assumption. }
  destruct (stk_split asegs mA (T + 2768) (T + 2872) (T + 3168) St ltac:(lia)) as (_ & St2).
  destruct (stk_split asegs mA (T + 2872) (T + 2888) (T + 3168) St2 ltac:(lia)) as (St3 & _).
  destruct (stk_carve asegs mA (T + 2872) (T + 2888) 16%nat St3 ltac:(lia)) as (_ & junk & R16).
  replace (T + 2888 - Z.of_nat 16) with (T + 2872) in R16 by lia.
  destruct R16 as [[Hwf Hb] Hw].
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hlen _].
  cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb.
  exists (le_bytes_to_word (firstn 8 junk)), (le_bytes_to_word (skipn 8 junk)).
  split; [split|].
  - cbn [cells_wf cell_wf]. tauto.
  - replace (cells_bytes [C8 (le_bytes_to_word (firstn 8 junk)); C8 (le_bytes_to_word (skipn 8 junk))]) with junk;
      [exact Hb|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r.
    rewrite (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.R_depot_defs.dep_le8_of_bytes (firstn 8 junk))
      by (first [rewrite length_firstn | rewrite firstn_length]; lia).
    rewrite (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.R_depot_defs.dep_le8_of_bytes (skipn 8 junk))
      by (first [rewrite length_skipn | rewrite skipn_length]; lia).
    symmetry. apply firstn_skipn.
  - exact Hw.
Qed.

Lemma sb_shad_geo : shad P + 512 + SZ / 8 = shad (P + 4096 + SZ) /\ shad (P + 4096 + SZ) + (sa_msz SZ - 4096 - SZ) / 8 = shad (P + msz)
  /\ 0 <= (sa_msz SZ - 4096 - SZ) / 8 /\ SHB <= shad P /\ shad (P + msz) <= K_HIGH_SHADOW_hi /\ shad (P + msz) = shad P + msz / 8
  /\ 9088 <= msz / 8.
Proof using Hn HA LOW LOR SPT HG.
  pose proof sb_geo as (Q1 & Q2 & Q3 & Q4 & Q5 & _ & _ & _ & _ & _ & _ & _ & Q13 & Q14 & _).
  pose proof (rv_shad Σ mX P n HA HG Hn) as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  pose proof (sa_msz_facts SZ ltac:(lia)) as (F1 & F2). rewrite Q4 in *.
  assert (P8 : P mod 8 = 0) by (apply Z.mod_divide in Q5; [|lia]; apply Z.mod_divide; [lia|]; apply (Z.divide_trans 8 4096); [exists 512; reflexivity | exact Q5]).
  assert (M8 : msz mod 8 = 0) by (apply Z.mod_divide in Q14; [|lia]; apply Z.mod_divide; [lia|]; apply (Z.divide_trans 8 4096); [exists 512; reflexivity | exact Q14]).
  assert (E1 : shad (P + 4096 + SZ) = shad P + (4096 + SZ) / 8) by (rewrite <- Z.add_assoc; apply shad_add8; [exact P8 | rewrite Z.add_mod, Q2 by lia; reflexivity]).
  destruct (sb_div8 4096 SZ ltac:(reflexivity) Q2) as (D1 & _). change (4096 / 8) with 512 in D1.
  assert (E2 : (msz - 4096 - SZ) / 8 = msz / 8 - (4096 + SZ) / 8).
  { replace (msz - 4096 - SZ) with (msz - (4096 + SZ)) by ring.
    exact (proj2 (sb_div8 msz (4096 + SZ) M8 ltac:(rewrite Z.add_mod, Q2 by lia; reflexivity))). }
  split; [rewrite E1, D1; ring|]. split; [rewrite E1, E2, S2; ring|]. split; [apply Z.div_pos; lia|].
  split; [exact S5|]. split; [exact S6|]. split; [exact S2 | exact S4].
Qed.

Lemma stk_hdr_zeros : forall (m : mem) kk, shdr m P msz SZ kk ->
  rw_cells asegs m (P + 32) [CB (Z.to_nat (msz - 32)) (repeat (Z_to_bv 8 0) (Z.to_nat (msz - 32)))] -> stk asegs m P (P + msz).
Proof using Hn HA LOW LOR SPT HG.
  intros m kk HD ZB. pose proof sb_geo as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q13 & _).
  pose proof (stk_of_rw_cells asegs m P _ HD) as S1. pose proof (stk_of_rw_cells asegs m (P + 32) _ ZB) as S2.
  cbn [cells_size csize Nat.add] in S1, S2. rewrite Nat.add_0_r, Z2Nat.id in S2 by lia.
  replace (P + 32 + (msz - 32)) with (P + msz) in S2 by lia.
  exact (stk_merge asegs m P (P + 32) (P + msz) S1 S2 ltac:(lia)).
Qed.

Definition bfacts (mA : mem) : Prop :=
  ART_A Σ mA /\ mem_inv asegs mA /\ wmono asegs mX mA
  /\ (forall a : word, aclient (live Σ) (frames Σ) (B + -16) (bv_unsigned a) -> mA a = mX a)
  /\ vis_rep L (shw P n :: rtA_allow Σ) mA
  /\ rw_cells asegs mA (B + -192) [C8 (Z_to_bv 64 (rz_size n)); C8 (Z_to_bv 64 SZ); C8 (Z_to_bv 64 8);
                                    C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (Z.b2z (from_primary n))); C8 (Z_to_bv 64 0x36d54)]
  /\ af_cells B s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A mA j0 /\ trc_cells B tr mA tb.

Definition W_1s (usp : Z) : list ivl :=
  [(P, P + msz); (shad P, shad (P + msz)); (T + 2872, T + 2888); (INST + 0x70, INST + 0x2d0); (PAB, PAB + 0x20000);
   (l_ACEIL L, usp)].
Definition W_1 : list ivl := W_1s (B + -144).

Definition smid_facts (m : mem) : Prop :=
  shdr m P msz SZ k /\ stk asegs m P (P + msz)
  /\ rw_cells asegs m (shad P) [CB 512 (repeat (Z_to_bv 8 250) 512)]
  /\ sec_core m PAB 0x4000 (k + 1) /\ sec_pad m /\ sec_junk m
  /\ (exists ws, u64arr asegs m PAB ws /\ Z.of_nat (length ws) = 0x4000
                 /\ firstn (length (sec Σ) + 1) ws = map (fun s => Z_to_bv 64 (s_mb s)) (sec Σ ++ [sec_new P n])).

Definition smid (ms : machine_state) : Prop :=
  exists (mA m2 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    bfacts mA
    /\ ms = MS (mkR (Z_to_bv 64 0x36d54) (Z_to_bv 64 (B + -144)) gp (Z_to_bv 64 tpA) t0 t1 t2
                 (Z_to_bv 64 (Z.b2z (from_primary n))) (Z_to_bv 64 n) (Z_to_bv 64 (P + 4096)) a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 8) (Z_to_bv 64 SZ) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B)
                 (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
               F (Z_to_bv 64 0x36d54) fc None m2 (seg_rom asegs)
    /\ munch W_1 mA m2 /\ wmono asegs mA m2 /\ mem_inv asegs m2 /\ stk asegs m2 lo (B + -144) /\ smid_facts m2.

Lemma sb_epi : forall (mA m1 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  bfacts mA -> munch (W_1s (B + -192)) mA m1 -> wmono asegs mA m1 -> mem_inv asegs m1 -> stk asegs m1 lo (B + -192) -> smid_facts m1 ->
  evt asegs smid (MS (mkR (Z_to_bv 64 comballoc_retS) (Z_to_bv 64 (B + -192)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 8) (Z_to_bv 64 n)
                        (Z_to_bv 64 (P + 4096)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 8) (Z_to_bv 64 SZ) (Z_to_bv 64 (rz_size n))
                        (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T)
                        (Z_to_bv 64 1) t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 comballoc_retS)) fc None m1 (seg_rom asegs)).
Proof using Hn HA LOW LOR SPT HG.
  ltac2:(KReplay.run1z (kr_t_RT_malsec_B ()) [] "#0|5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q!sM%;O1S1<O1S1=pB1!t@$>Q1>Q1:!s%Jg002]S1?f?O1g004;S1@g005Qg006mS1Ap,1Bg007JS1BQ!u577hS1CQ!u8'DO1S1EO1S1FO1S1GO1!s>%HO2S1IO1S1Jf@f?O3g008MS1Kg009cS1LfAf@!s<$;:S1MQ1LfAO2g00<PS1NQ1LfBp,2loQ1IO4g00=dS1OfC!u'$?Fg00@dS1Pg00A?S1Qg00A[S1R!u#5!s%1!vz$S!tp%T!ty'UO1S1VO1S1W!s7%XO1S1Yg00B9S1Zp,1nO1O2S1[Q!t@$CUS1\g00CoS1]g00DMS1^Q!sO'Q1R!wr&_O2S1`g00DmS1aO3S1b!sg%EKS1cQ1A!sZ1WO1S1d!uz$EgS1eQ!uE&!w/&f!s6$C!s%-!sB,gO1S1h!s2%iO1S1jO2S1kO2S1lQ1PQ1\Q!tx$FD!tA+O1S1mg00G^S1n!s9&3S1o!sU+Q1^p,1P!tD$!v@$pO2S1qQ!u@%r!sN/g00I4g00JKS1sp,2Σ!t-%tQ!s[%u!s[&v!s[$cQ1Ag00K`Q1_O2!xS$O2S1w!sC+!s%$eQ!uh&!x#%hO1S1xO1S1yO1S1zO2S1{g00M=S1|O2!sq$g00NPQ!tP0}O2S1~!t$'}Q!v2$20!t9+p,1BQ!yM6!w#%6!y8%!s$,S21O2!sk&2!sk%g00OiS23p,1PO2S24!t&/PQ!vz+2S25Q!t^$26!sI'!zmD!xY+5O1S27!t]3O1S28!s1,9!t<0:!wh/!s@+!wX%2;!wX%2<!tY'n!zG-2!s%LC!y1$!s$B2S2=!t5$QQ1ag00QC!wj02>O2S2?!xl,2>!ts$!vK&@!s?&23g00RX!sa1AO2S2B!sa-AQ1Y!sa+C!sa+Q1tO2S2D!yv't!u^=XO1S2E!u91S2F!s{+GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2!y$$QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO!yn%[Q2Zg00SoS2[Q1Lg00UBS2\g00V^S2]g00X2S2^g00YFS2_Q19g00YlS2`O2S2aQ!s9$Q1!tr$bp,2gpQ!sL'[!td$cfEfDfC!sO'_O2S2d!s4%!xy$2S2e!sC'!{1&!yP$fO2S2gfBfAf@f?f>f=f<Q!s`'!#3d+2S2h!t@+\e!s<,iQ!s~'g00^AS2jO2S2k!tH+BO2S2l!tH+!yI%_[Q1_O1O2O2S2m!sC'!#5e'!#5\$2!t0&o!sF&!yo%p!sT-3!sG%qf;f:f9f8OOp,1Fg00`8S2rQ2aO1S2sp,2fcg00aPS2tQ1:O1S2ufFg00b2S2vQ1LO1O7O3f0!wm%!wv$bQ2YQ!wq$Q2\Q2]Q2^Q2aQ!wB+cfIfHfG!vH$eQ2gfF!wF%!vg%!s=$hQ!v;&kQ2lQ2mQ2oQ2pQ2q!w,'!t}%Q!tp&Q2ufJQ!t^2!tU$1PQ1lQ2X!t^AMfLfK!t^,J!to%!tf%!t^B!u+&!t^5N!t^3!tU$1PQ1oQ2W!t^AQfPfO!t^,N!to%!tf%!t^B!u+&!t^5R!t^3!tU$1PQ1rQ2V!t^AUfTfS!t^,R!to%!tf%!t^B!u+&!t^5V!t^3!tU$1PQ1vQ2U!t^AYfXfW!t^,V!to%!tf%!t^B!u+&!t^5Z!t^3!tU$1PQ1wQ2T!t^A]f\f[!t^,Z!to%!tf%!t^B!u+&!t^5^!t^3!tU$1PQ1~Q2S!t^Aaf`f_!t^,^!to%!tf%!t^B!u+&!t^5b!t^3!tU$1PQ20Q2R!t^Aefdfc!t^,b!to%!tf%!t^B!u+&!t^5f!t^2!tU%1PQ22Q2Q!t^Aifhfg!t^,f!to%!tf%!t^B!u+&!t^5j!t^3!tU$1PQ24Q2P!t^Amflfk!t^,j!to%!tf%!t^B!u+&!t^5n!t^3!tU$1PQ26Q2O!t^Aqfpfo!t^,n!to%!tf%!t^B!u+&!t^5r!t^3!tU$1PQ2:Q2N!t^Auftfs!t^,r!to%!tf%!t^B!u+&!t^5v!t^3!tU$1PQ2<Q2M!t^Ayfxfw!t^,v!to%!tf%!t^B!u+&!t^5z!t^3!tU$1PQ2=Q2L!t^A}f|f{!t^,z!to%!tf%!t^B!u+&!t^5~!t^3!tU$1PQ2?Q2K!t^@p+01Bp+01Ap+01@!tg,~!tx%!to%!tgB!u5&!tg4p+01C!tj3!ta$1PQ2@Q2J!tjDFp+01Ep+01D!tj+!s}$!u/2!t~%!tvB!uD&!tv8G!tv3!tm$1PQ2BQ2I!tvDJp+01Ip+01H!tv0G!u;2!u22!u#A!uP-!u&8K!u&3!ty$1PQ2CQ2H!u&DNp+01Mp+01L!u&0K!uG2!u>2!u&E!u\3!u38O!u33!u&$1PQ2DQ2G!u3DRp+01Qp+01P!u30Op!uP1p!uG1!u3E!ue3!u38S!u33DQ2Gg00cPQ!#Qu+A!#V0$e3S2wp,1P!#Q^%TO1S2xO2S2yg00fGS2z!#YH,_O2S2{O2Q2wQ1AQ2f!#Kc,O1S2|O3S2}!t402|Q2zg00fdS2~Q2~Q1m!#QA%!#LE+30!t%%31!t%%25O1S32O3S33Q!#Q?%aQ3!sQ$!#Ub'|Q!u/'O2S35!s=&32g00gAO2S36!tV,32!tY$!u_'2z!#TK,!tG$7O!t<$8!#VA%28O1S39Q37O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?!#Pg$2}Q3?!y&DWp+01Vp+01U!y&0T!wy$p!yL1p!yC+!y&E!ya3!y&8X!y&3!u&$1PQ33Q3>!u3D[p+01Zp+01Y!u30Xp!uP1p!uG1!u3E!ue3!u38\!u32!u&%1PQ34Q3=!u3D_p+01^p+01]!u30\p!uP1p!uG1!u3E!ue3!u38`!u33!u&$1PQ35Q3<!u3D!s'$bp+01a!u30`p!uP1p!uG1!u3E!ue3!u38d!u33!u&$1PQ36Q3;!u3D!tx$fp+01e!u30dp!uP1p!uG1!u3E!ue3!u38h!u33!u&$1PQ38Q3:!u3Dkp+01jp+01i!u30hp!uP1p!uG1!u3E!ue3!u38l!u338Q3:!s_$Q1?p+020O1!#ip$haS3@p,2Σp+0!#d{$PQ1MQ!~r$!s6+KQ1Lp,2mX!s;%!#6V$:g00j6g00kO!#a8%g00le!s2&!#fJ'B!#f5$2g00n=S3AQ19f0O2O4S3BQ1\Q1=p+023f1O1!t1$f1O1O3!#pZ$i201apB1120!t}%ngS3!#c4,g010>S3Dg010^Q1]Q1]O2S3Eg011>p,1P!#^x$g012Z!#c+&3S3F!u=,g0145S3G!ug'Q1IQ!sv$5MS3Hg016dS3IQ2iO1Q3DQ3HQ3IQ2hO1S3J!s7-d!sE0e!s40!#_A$18;g018X!#l[&O2S3K!sN4!#d5,C!s+=!s//DO1!s$AS3LO2S3M!vL$:9S3NQ3HO1O3!s$,S3OO4!v'%:YS3Pp,1Bp,3s0Ap,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9Ap,4s10!s,%1A!vv$p,2j0O?g01<5S3Q!t0%2tr!sC'tbO4O2!s$,!|oC20p+01op+01n!|o0m!{f$p!}91p!}0+!|oE!}N3!|o721!|o3!|R,3!|R24!|R74!|R'Q!{k/6!{k8!{f+Q!{a/Q!{+%!so&!{#+4!{#$!x=%Q!x8w4!x8&Q!x324!x37!u~/5!u~75!u~87!u~U5!u~25!u~~!u~$5!u~:5!u~4!{1D4!yM$p+022!{1/21p!{N1!{E2!{1E!{c3!{185!{12!ww+7!ww78!ww8:!wwU8!ww28!ww~!ww$8!ww:8!ww5!ul49!ul8;!ulU9!ul29!ul~!ul$9!ul:9!ul2!zcD8!y%$p+026!zc05p!{$1p!zw1!zcE!{=3!zc89!zc3!we0;!we8>!weU<!we2<!we~!we$<!we:<!we3!uU5?!uUU=!uU2=!uU~!uU$=!uU:=!uU0!z:D<!xS$p+02:!z:09p!zW1p!zN1!z:D!zl4!z:8=!z:3!wN1A!wNU@!wN2@!wN~!wN$@!wN:@!wN1!t|9A!t|2A!t|~!t|$A!t|:A!t|-!yJD@p+02?p+02>!yJ0!wz$!yg-p!y^1!yJE!y|3!yJ8A!#DN2!vu5C!vu2D!vu~!vu$D!vu:D!vu/!t`/E!t`~!t`$E!t`:E!t`+!xUDD!vi$p+02B!xU0!{]&!xr+p!xi1!xUE!y/3!xU8E!xU3!vY'G!vY~!vY$H!vY:H!vY+g01=RS3R!#c42S!#d@%!$9Q,3T!s:'!sH$U!#db&7O2!#4|'000S3Vg01>CS3WQ!$>I&3X!sa'tO2!s1'!s?$Y!s4'u!sl3ZQ3W!$:^13[Q3TQ!sZ+2;!sZ3\g01?4S3]Q1fQ1jO2S3^!$9w$Q1fO2S3_!t='jO2!s?'k!sl3`!sK'!sY$ag01?\S3bg01@8S3c!t&%f1O3pB0000i212HapB0121S3dQ3aQ3b!si'!t'/!sF$eQ!tl&zO2S3fQ!ta,z!ta,{!ta3g!s|&!tL&z!tL,!tF'h!tF1{!tF3iQ3RQ!#i|'j!x''0O2Q3UQ34!t>1k!wC$!#k[/3l!t&'!#jt,mQ!xv+1`!u'3n!ua'R!$HP$3oO2S3p!ui,3o!ui,eQ1f!s7$S3q!so3r!ut03o!ut5s!ut0!sh0!sF$tQ3R!uF3uQ!u5/2!w:4vQ3W!$;H+3w!sO%!$Cw$!zC,1!t|4x!#\Q$!s%03Dg01@\S3yg01AHS3zg01B4S3{Q1]g01B]S3|!s1%CFS3}Q!s%4g01CeS3~O1O1S40O1S4!s0$2O1S43O1S44O1S45O2S46Q!s~$Q!sy$Q44O2S47!s:10O2S48!s:03}Q!t,$2!s6'~O2S49O3O3S4:O3O3g01DDS4;O2Q3NQ3yO1O3S4<g01E0S4=!s8$g01EPS4>!t4$>!uI%EnS4?Q1]f3O2S4@f6Q!s5%!tg$AO4f1Q!sW-!s+'!sI$6O2S4Bf5g01FLS4CQ1]O1O4f6Q!s2,2!s2,O4g01FjS4D!s7$g01GHS4Eg01GlS4F!s;'HWS4Gg01I6S4HQ4Hg01IVS4Ig01J6S4JQ!sQ&Q4GQ!sG$Q!sB%ZS4K!uI%KES4L!s1&hS4MQ1]Q27O2S4Ng01LKS4O!xi$pO2S4P!vY$LnS4QQ!sQ%!$@M&2S4R!u&$MUS4SO7Q2tQ4HO1Q4E!tR7Q!ti9Q!td$Q!tA&aO2S4Tg01N5S4UQ4NO4Q!t&j29O2S4VQ!u>0!z6$WO2S4X!t8&S4Y!t;aL!s+$!t0%!yJ$Z!tO'!vQ$[O3Q4Qg01N\S4\!uq-fO2S4]Q11Q1i!z[%^!ta+_!vzgYO2S4`Q4U!tl'DO2S4a!t3+b!unm!|'$cQ4PO3S4d!w9$!sE%!v&'!$ZF14WO1S4e!~~%f!s,%gO2S4hO3S4i!tq+j!tqaR!tX$c!su+k!su'g01O?S4l!szVT!sz$!tq'!sSBi!wD$!xd%]Q19O3S4m!sa&O7O8!s$/g01Oc!ss,IO2S4ng01PEf0f2g01Q7S4og01QQS4pg01R1S4qO2Q1\Q!s6%Qf0f2O2Q4qO3dg01S=!wA$af1O3O4S4ri224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:Q!#9f41cQ1Af5Q1pO2f1!#<T&f6!#B\$29!#6V$s!sN&3Q!$X/'!sO$Yf7O2S4t!sE&7!#4u%u!sz%!yl%vO2S4wQ1cf7f8O2S4xQ1!$%}&!sZ$!sM%y!sy%4yQ3qO2!#;q0!s+D125!s+$6!s+$7!s+$8!s+$9!s+$:f0Q2>!#DS,!#=w%!$ax%}p,1Bf}p!$0V&Np!#|v%2>p,3LOR!s+$WO=i2;7__arith!wl$;i2<7__sat22!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%30!s7$Di2E!s7&1!s7$Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%H!wn/p,1B!wp&!#EU%4z!wp&g01S\S4{Q1LQ1Jp+02!s'$I!#Kz$f2!#Lh+g01U?S4|g01UZS4}!yM%Q1Ig01V4S4~Q!#@_6!s%~!s%/45O1S50!#uF35!s72!s$5S52!s953!s954O1S55O2S56!$aD%57!|t$5!$Z#$58O2S59Q1PQ!v:%56!$2v-5:Q1cQ32!sS&;O2S5<!sS0!$^[%!$]Q-!$aX'y!t\3=O2S5>O2S5?!wN&!sb6!s/+x!s]'@!sj/AO2S5B!t_&CO2S5D!t_4j!$_222nO1S5!$_%'S5FO2S5G!#OV%!sX1!t='S5HO2S5I!t9$O2S5J!t61tO2S5K!yf'tQ1RQ2EO1S5LO2S5M!tp&NO2S5O!s`1}O2S5!{N%!t+%S5QO2S5RQ3bO2S5SO2S5TO2S5UO2S5V!{V$VTS5WQ59Q!{&-!u'$GO1S5XO2S5Y!xQ'ZQ58!s[$W?S5[Q57Q58Q!s<$g01WgS5\!#71,]f0i2I1xpB012I!s9%!#Dk$XLS5]Q1cf1f0O2O1i2J1y!sM$J!sS%S5^Q56Q5Yg01XjS5_!#8<6A!t1$!t+'!s19A!sS&4o!tH%YPS5`!tV+Z3S5aQ1A!tV%S5bO4O2i2K1m!sf$Ki2L1n!s1$LS5!vs&!sq%!v|$Q55Q5Xg01ZWS5dg01[<S5e!tp,4~Q4~!th:5e!so&4~f0O1O2!uo'fQ54Q5X!sD&5XO2O<OBS5g!$':%P!s@%!wX'hO<Q5]Q58O1O6Q3SQ3VQ3XQ3ZQ3[Q3\Q3^Q3`Q3dQ3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3nQ3pQ3rQ3sQ3tQ3uQ3vQ3wQ3xp-0!w=63DQ3yQ3z!#Mp0!{-$iQ4:O3S5jQ!#MD0Q!#M<%!#L^6B!#LC-S5kf2!#Lr%5O2S5l!#M=-Af3!#Lb-Q!#L]%!#CXX!#IE$R!#JDg!#F?-!$tV%2S5mQ4RO3S5n!#JW,gO2S5o!tCh!#H^-5O2!#Eq&5p!uBga!#HP$5q!#Ez/S5r!t'`5o!su$!#JW'5s!#Gm,[[S5t!sc7g01\?S5u!sB7f8O6S5v!tEBn!#Jf6HO2S5wO3S5x!#Gn5Q4nQ4rpB21!#AC%!#?>$!#En$!#Ef$!#E^$7!s+$8!s+$9!s+$:i2M4__p!#Fl$M!|T9!#Ef$2!#8v&f2f3O2f4O2Q!#EW$!#EM$3!#@4$5yO2Q4xQ4}f;!sV&6f7O2!#Fl%!u@$z!#E>G!#E2C!s+$Mf0Q5Z!#E/3!#EI'!#48%Bp!$DL&Sp+02?!#E5/<!vN$;!s+$!s2%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$HO4Q4|Q5<Q5VQ5WQ5<!#;B&Y!#?B/{Q5;O2Q5[Q5:Q5;Q!s7$Q!#::2!#7:&cQ!#9c&Q5g!$KR,!s/'!#7/$!t-/|!#6r%;!#6r~!#6r=47Q5jO3S5}!#6gL5l!#\+/6Q!#\q0@f2Q5kO4S5~!#6Xb!#S2$!|s%!$|OO!#Ch-!s%JV!#D5-!s$WS60O2S61!#79g!#[i-hO2S6!#7<'63!#7<f!s+%!#U['1!#G/$3!w3~1CQ2!%/f$64O1!s$WS65O2!tr,_O2S66O3S67Q4QQ!#;RK!#:uD!#::D!#9e+Q!#9`8Q!#9@B!{B%!#9#7!#9%`!#8y@f1Q60O2Q!#Wa&!s%${Q65O!%2&$S68!#9134Q4gO2!#9-'<Q1cf7Q1Af6Q1H!$$b$!#W6j!#9&+{!#W<<Q32p,1Bf]!#9''c!#9'4!#8q$!#9't5<eQ4|Q5DQ5UQ5WQ5D!#9/+5>O2S69Q5C!#9%%?Q5CQ!s7$!#9%I5>Q5>!#H~&>O2!#8l%C!#H`~!#H`D3O2S6:Q4:O3!#8t1S6;!#8w15~!#H4-6Q5lO4O4S6<!#8X`L!t&$mQ4PO3!#do/!#6el2Q1gO1S6=O2S6>!#6m'?!#H&k2n!#H&+6@!#7le5o!v-,!#H#'6A!t$ac!#6K/S6B!#5@c!x&+O!s/$AO2S6C!u,%!#GWs!#GOA1Af!$%A$!#hb$s!#f+%6O2S6!%:D%f6!$i2$5yO2S6EQ1c!#GH$S6F!#G\/!u?$Q!#GSs69!#5O=2>p,1Bf~!#5O&!#GO~!#GO1JQ5TQ5W!#]Z/!#_85!#>S=!s8%EO1S6G!#>%DHQ5FO2S6IO2S6J!#:K%6HQ5HO2S6K!#]%$6LO2!#6}+!sR%MQ!s<$5[Q6JQ6LQ!s7$!#6}I6IQ6!#Z4&!st%NO<g01\c!sp$LQ4op-0!t/$O3!#78~!#78+1]Q4<!#H[8@f7!#~/5!zi$Of7!#XY,6Pf4Q4BO4!#~h35l!sO/!#~G0!#7We!#5N$4eO2S6!#I?&2!xE$R!#4e%!#Y+h!#F3U!#fC-F!zMC!s$%S6SO2S6TQ4QQ6Q!#5w'U!u2D!#}c`!t?%!vi%5E!#99'!szD!#|9D!#zhDk!#8KC!#YB89O6!y6H!x#$6!~1$V!#8n&!s4$W!#8n=!#YKdN4__x!s@%N!#9$?!#9'&6!zu$!#xW$cQ6Sf7!#Gj'6Sf8!#GW$4w!#GH%>!s>$K!#xI%!uF$X!#wbt!s+$N!#9/+MQ1tp!%RZ-!#wu8qfr!#G^'W!#9:4!#8t$!#G^uJ!#G^$OQ5SQ5WQ5O!#7_+1tO2S6YQ5N!#G^%KQ5NQ!s7$!#7_I1tQ1t!#jm&t!#G^'N!#G^~!#G^-!#G,,!#Fhj!#5y'!#FhJ!#F$D!#EKD!#DkD!#D>tLO2S6Z!#D>~!#D>A!~9$!#D>%6DQ6EQ!#Cq3L!#CqwY!#Cq=!~&$Bfq!#Cq~!#Cq9RQ3b!}Y$R!}Y-}O2S6[Q5Q!}Y&PQ5QQ!s7$!}YK}Q1}!}Y'!st$\!}\&Q!}\|!#Q^%!#Au+?Q1]f1O2S6]!}\+!#:xP3!#:xB5x!{/2!z}F!z_'4}f1!z3&0!#9/%^Q6^!z6&!yp'!yR$[p,1BO!sw%!xutg01]IS6_O4!s$,g01]eS6`Q3DQ3Eg01_CS6a!xh%p,1PQ25O4S6b!sF%Q!sA'!#is+32O4S6c!sF35>Q5BO4S6d!s@4GQ5IO4S6e!s@31tQ5MO4S6f!s@4}Q1!sZ$g!xk$EO1S6hO3S6iO3S6jO3S6kO3S6lO3S6mO3S6nQ1IQ55O3eQ6`Q1J!s564~g01_cS6oQ3OO1O1O3eO:!$VE+!$1I%!vB$a>S6pQ1:Q2a!s+$!$XgA!$21$p+02!%BU/2Gp+02Fp+02Ep!$Y60p!$]N$!$XgB!$YK2!$Xg$f0!$Xf-!%B]/i2O1b!zL$OQ6p!zL$z!vp$\!u>$!%`i$~f0Q5XO2S6qO2Q2bO3i2P1z!s]$Pg01a!~i%!sV&O1S6rQ6rQ2~Q4z!s_&s!$%/,:!#64$Q6rO2!~_qQ!~\6!~R-!}x?g01b9S6t!uy$i!#:D&!u2$uO3S6vg01b\S6w!~C,!~AA!vd']Q2~!~9%4gO2!sy&xQ6^O3!~<%f0!~3$!$9P$!~3s8Q3A!x2$!x8$4zO2S6yO2S6zg01cCS6{Q4zf1O2O6!xb2Q6!x&'|O2S6}!xf$g01daS6~Q1:Q6}!{Q8!z'$!{P+K!{U,!{P0H!{UA!{PE!$az2!$a9&a!{Q/L!{Q/!{L%g01e=Q1Lg01fUS70Q3MQ6y!u%'Q3K!t@$!tL@,1F!t3%!vy&gO2S71!#4B26|Q6zO4Q6hO3S7!%vx$!v0$OF!~x06}!~x~!~xC!vN2!~y-g01h1!v8-!tk4!teIe!thU!v~+!t`%3KQ3MQ1}!#AZ$!#4R-!#70'LQ6qQ3OO!}0%P!#3Z~!#3ZOQ5xQ6wQ6v!#37Q6^Q6x!~}~!~}+S73!%NN&IQ6sO3S74Q6~!s7&!w%/Mf0!w$-f2Q6sf0O6i2Q1H!sr$QQ6zQ!#3T$2O2S75O6!#9G0N!ws'!x7&q!wu+73Q!tE2!sS+M!sS$f0!sR'p+029!tJ&!tE,75O6!#GH$p+01[!tF1c!t>+2!y5{!#EJ6!#`&,2O2f1!#`#,76!#_KfZ!$5x$77Q!$3b'5mQ4hO3S78!#PK3!sw@ZQ4QQ!#;A$78Q6uO3!#FE&!#NDG!uy&!#F@'p!$2w$1!$3B$79O2!#yy$!#;N$2!#;N+!$gU/!#MV%!{U%!#6+$,3LORO!t@%!{`r!yM'!yB2f0!$mR%!y?5!y9/!yK%!#3Np!xx:_!x2Ji!xu$^!x#J!wv/!$W',cQ79!$pK2!#4/%p+01]!#K@x!}y++029O[g01i[S7:Q!#=3`71Q!#<d,Lf0OGg01jbS7;!&<M%!s/~!s/A!&>B$PQ1\Q7:f@!#>J%!ub0!&'q%!uh&_Q19Q71O2S7<!&&,&f7f6f5!v+Af4f3f2f1!#>'&rQ3MO1S7=!#>3&f0!#>0+S7>!%6i%@Q72p+02\f0!s8&K!#76%!s8,MQ1Lf0O2!#7R$f0!#6d%zO4O2S7?!$+O$i2R2m'!z1$RO2i2S3t6!s5%SO2i2T3t5!s5%TO2i2U3t4!s5%UO2i2V3t3!s5%VO2i2W3a7!s5%WO2i2X3a!sq&XO2i2Y3a!sq&YO2i2Z3a!sq&ZO2i2[3a!sq&[O2i2\3a2!s5%\O2i2]3a1!s5%]O2i2^3t!sD&^O2i2_3t!sD&_O2i2`3t0!s5%`Q2\f2O1!%3<$!yc~!ycOBQ!x44^!x44!s8%!wk'!we'!w^'!wW'!wP'!wI'!wB'!w;'!w4'!w,'!v~'!vw'!vp'!vi'!vb'!vI~!vIPC!}-8?!}--!|{`!|s9!wb2_!wb4_!wb~!wbCQ2\f6!{7~!{7@!wc1E!wc8A!wc~!wc5a!wc4a!wc~!wc=!wQ~!wQGF!wQ8Bf>!wQ~!wQ3b!wQ4b!wQ~!wQ;Q2\f:!|-~!|-7!wR1H!wR8Df@!wR~!wR3d!wR4d!wR~!wR5!w@~!w@>I!w@8EfAf=!w@~!w@1e!w@4e!w@~!w@3Q2\f>!{d~!{d-!wA1K!wA8GfCf?!wA~!wA1g!wA4g!wA~!wA,!w/~!w/5L!w/8HfDf@!w/,<!w/~+02h!w/4h!w/~!w/'Q2\fB!{B~!w03N!w08JfFfB!w0,>!w0~+02j!w04j!w0~!{1{!vv1O!vv8KfGfC!vv,?f;!vv~2k!vv4k!vv~Q2\fF!zxw!vw1Q!vw8MfIfE!vw,Af=!vw~2m!vw4m!vwx!ve~R!ve8NfJfF!ve,B!~X$!ve|n!ve4n!vevQ2\fJ!zVn!vf1T!vf8PfLfH!vf,Df@f<!vf|30!vf3!s8&!vfk!vTuU!vT8QfMfI!vT,E!}}&!vTz1!vT41!vTnQ2\fN!z4e!vU1W!vU8SfOfK!vU,GfCf?f;!vU{3!vU43!vUh!vClX!vC8TfPfL!vC,H!}J+!vCx4!vC44!vCfQ2\fR!yj\!vD1Z!vD8VfRfN!vD,JfF!#8R%!vDx6!vD46!vD`!v2c[!v28WfSfO!v2,K!|o-!v2v7!v247!v2^Q2\fV!yHS!v31]!v38YfUfQ!v3,MfI!#7U'!v3v9!v349!v3X!uyZ^!uy8ZfVfR!uy,N!|</!uyu:!uy4:!uyVQ2\fZ!x~J!uz1`!uz8\fXfT!uz,PfL!#6X+!uzu<!uz4<!uzP!uhQa!uh8]fYfU!uh,Q!{a/!uhB5!uhU=!uh4=!uhNQ2\f^!x\A!ui1c!ui8_f[fW!ui,SfO!#5[+!uiB7!uiU?!ui4?!uiH!uWHd!uW8`f\fX!uW,T!{-/!uWB8f4!uWS@!uW4@!uWFQ2\fb!x:8!uX1f!uX8bf^fZ!uX,VfR!#4^+!uXB:f6!uXSB!uX4B!uX@!uF?g!uF8!zS$!uF,W!zS/!uFB;!zS$!uFPC!uF4C!uF>Q2\ff!wp/!uG1i!uG8efaf]!uG,YfU!#3a+!uGB=f9f5!uGQE!uG4E!uG8!u56j!u58ffbf^!u5,Z!yx/!u5B!#E4$2!u5OF!u54F!u56Q2\fj!wN%!u6-l!u68hfdf`!u6,\fX!~d,!u6B!#Jd$4!u6OH!u64H!u60!t|,m!t|8ifefa!t|,]!yE/!t|B!#C%%!t|51!t|<If1!t|2!s8,MQ1L!$s\$N!s0$!$6:-!u@$2\fn!wJ%!uF$o!uF8kfgfc!uF,_f[!~0,!uFB!#HX%!uF53!uF06pQ7:!tJ8lfhfd!tJ,`!xj/!tJB!#@v%!tJ54!tJ,Q7:!vk0Mf5O3S7@!vn0!s;$!vn,5!vn+5!vn1S7A!vq%1O1!$@f$i2a2ms!{V$a!t60Lf4!w{2!s8,!t3$4!t3+4!w{41PQ7@Q7A!$U4+!vR1nfjff!vR,bf^!~P,!vRB!#GH%!vR56!wv-!yF$!u@'Of7!u@2Pf8!u@/8!u@+8!u@1!s[0Qf9!s[/9!s[+9!s[/!uh;rfnfj!uh,f!uj/!uhB!#<T%!uh5:!uh3!ty'Sf;!ty/<!ty+<!ty0!sG+=!sG+=!sG,!u@;vfrfn!u@,j!uB/!u@B!#7v%!u@5>!u@3!te$?!te+@!te-!$R{$6!$Kl$@!$\Y3qf0!$\X%p+03ZfB!$^+%Pf9Q4!$TE%p+01A!$`v$!sg5sQ4z!sh-YfAO3!tC1!ta$C!$T=1f1!t,0B!t,%!'[V-!s}$!$U7%p!t9&!u:7f0!tP1]fE!u:+2Q1If0!u/81I!s]$S7B!$_N%Cp+03\fD!#4l$1:Q3MQ1:!xE;~fzfv!xE,!zn$!xI'!xEB!}o&!xE%!$k#+fF!xD/!u7$!$jw&2f!s+$!tXE2_!&pU%!t_]Q3M!t`>Pg01k<S7D!#@5%!#@>'7!#U?I!s/y1PQ!'cp$!s0$\!#9r9!&#9'Jp+01!#q,&!&m6$Bf}fyfufqfmfi!vNBefaf]fY!vN5U!#9~,!wq7=f<f;!tE+!#}z-f4!tBB3f2f1f0OOS7E!tE3!~m-S7F!#?4&g01kVS7Gf?f>!#7w,!s5-MQ1Lf>!#50%!}1$>!}1-1Of>O!'T9$7!%S|%O2i2b2t!%%s$bO2i2c2t!$Zi$cO2i2d2t!~=%dO2i2e2t!}>%eO2i2f2a!%&M$fO2i2g2a!sl%gO2i2h2a!sl%hO2i2i2a!sl%iO2i2j2a!sl%jO2i2k2a!#ED$kO2i2l2a!zU%lO2i2m2t!sB%mO2i2n2t!sB%nO2i2o2t!%#M$oO2i2p2m!sP%pO2i2q2mA!s4$qp+03^Q!{C0!{:~!{:Gp+03m!{=FMp!'9s&E!{=0Af|fxftfpfl!'F\Cd!#Bk$!{=5T!#B=-!yv+Q7G!tl$!yt0!s8,!yJ,!yD'!y>'!y8'!y2'!y+'!x~'!xx'!xr'!xl'!xf'!x`'!xZ'!xT'!xN'!xH%fE!x7$!x-~!x-Kl!x-FLp!'<7&D!x-0@f{fwfsfofkf!&zCA!#TR$fW!x-5S!#4E0!#3G4S!#KR6!xL$lfS!xL2!s8,MQ1LfS!#3E-S!#3E0S!#3E$!xv~!xv>f}!xn~!xn>!xe+k!xeFKp!'Aq&C!#8e+~fz!#Dd$fjff!xbB!#Dy%!xb5R!#:%@!tK$!#:+e!tE>!y`2kfR!y`2!s8,!y`$R!y`/R!y`1R!y`~!y`<fy!yX~!yX5!yO+j!yOF!#@P$p+01B!x0,!#@P,f!$icA!#@P$fU!x05Q!yOE!tK%!yRtQ!yR<jfQ!yR2!s8,!yR$Q!yR/Q!yR1Q!yR~!yR4fu!yJ~!yJ+!yA+i!yAF!#>T$p+01A!ww,!#>T,!'_lC!#ZA%!ww5P!yAE!tK8!yDhP!yD<ifP!yD2!s8,!yD$P!yD/P!yD1P!yD~!yD+fq!y<~!y3+h!y3F!#?Y$p+01@!wf,!#?Y,fc!wfB!#ar%!wf5O!y3E!tK:!y3fO!y3<hfO!y32!s8,!y3$O!y3/O!y31O!y3~kfm!y'u!xz+g!xzF!#?n$f~!wR,!#?n,f!'JbA!#]i&!wR5N!xwE!tH9!xtdN!xt<gfN!xt2!s8,!xt$N!xt/N!xt1N!xtwfi!xll!xc+f!xcF!#?&$f}!wA,!#?&,fa!wAB!#op%!wA5M!xcE!tH;!xcbM!xc<ffM!xc2!s8,!xc$M!xc/M!xc1M!xcofe!x[c!xR+e!xRF!#<n$f|!w0,!#>;,!'xcC!#qV%!w05L!xRE!tH=!xR`L!xR<efL!xR2!s8,!xR$L!xR/L!xR1L!xRgfa!xJZ!xA+d!xAF!#;|$f{!vw,!#=I,!+%U%!vw=!#x=%!vw5K!xAE!tH?!xA^K!xA<dfK!xA2!s8,!xA$K!xA/K!xA1K!xA_f]!x9Q!x0+c!x0FCf~fz!vc,!#<W,f!'bJA!#u^&!vc5J!x,E!tE>!x&\J!x&<cfJ!x&2!s8,!x&$J!x&/J!x&1J!x&WfY!wzH!wq+b!wqFBf}fy!vR,!#;e,f]!vRB!$+W%!vR5I!wqE!tE^!wq<I!wq<bfI!wq2!s8,!wq$I!wq/I!wq1I!wqOfU!wi?!w`+a!w`FAf|fx!vA,!#:s,!+6:C!$,K%!vA5H!w`E!tE`!w`:H!w`<afH!w`2!s8,!w`$H!w`/H!w`1H!w`GfQ!wX6!wO+`!wOF@f{fw!v0,!#:%,!+>:%!v0=!$3@%!v05G!wOE!tEb!wO8G!wO<`fG!wO2!s8,!wO$G!wO/G!wO1G!wO?fM!wG,!w>+_!w>B!#~80g!#~1s!tBy0!tB@!w82_fF!w82!s8,!w8$F!w8/F!w81F!w87fIQ4|!w#&^!w#C}fyfu!uc,!#6~,fY!ucB!$=v%!uc5!'IR,S7IQ7IO3S7J!ul0^fEO3S7K!uo0!s;&L!ur,EO2S7M!uu,E!uu,S7NQ1OfEO1O2S7OO2S7PO2S7QO2S7RO2p+03NQ4|Q7JQ7RQ4oQ7:Q7IO2!s:$KQ7Qg01m1!t^'p!$/}$g01nMS7SQ1J!s@0g01ojS7TQ6n!$04&!%w<'!%v}'!%vl'!%v['!%vJ6!u3%U!$0a%VO3S7WO3S7XO3S7YO3S7ZO3S7[g021HS7\Q3EQ3EQ7;g021iS7]Q7]Q1Pg023=S7^Q7]f0Q7[O3S7_!vH$cg023TS7!&u_%f0O3S7aQ!s6+1O3O2!sM%41S7b!s=,Q!s3+!sZ$c!yl%i2r1q!yq$rO2i2s1p!s3$sS7dQ6bQ6mQ7DQ!te'Q!tS'Q!tA-Q6bO3S7e!tE$!t3+!s<&fQ!t7'!t2%Q6b!wi$^Q7]Q6b!uQ$!sy'eQ!sk+fQ7fO2O2S7gg024NS7h!{M$!sZ$6bO3!sh-ZO3!xo$!tA$2O3!%c'~!%c''!%bg-!'8OVZQ4QQ4Z!&@b&7i!%c?I5mO3S7jQ4QQ7j!&%hN!%bI'PQ1cf0f0O2S7k!%]`&f!|v$lQ7l!wq%!%b3-!&mQ/O!%]]x7geO4O4Q!{w%7dQ6cQ6l!z9FcO3S7m!z93!s<$n!z94c!z9-c!z90mQ!sk+nQ7n!z9%og024hS7p!z9-c!z9,c!z9%!zX,c!sE3Y!zX,cO2O3!zZ~!zZQ!z,C5mQ4QQ5m!ywZ!yn$f1f1!yc632!&qE,!sk$!ybto!yb3dQ6k!ybFdO3S7q!yb3!s<$r!yb4d!yb-d!yb0qQ!sk+rQ7r!yb%sQ!y]0d!y>,d!y]&p!y]-!sE1Y!y|0d!sE3X!y|,d!y|%!y~w!%kF>l!%q@^!&+\$=O2O3S7tQ4QQ7t!%xC'!siH6CO3S7u!sa$u!zqJ!zh&!%l7&5=O2S7vQ7vO2!s;,AO2S7wQ7w!{-,f0Q2>!%yHxQ7s!zw3eQ6j!zwFeO3S7x!zw3!s<$y!zw4e!zw-e!zw0xQ!sk+yQ7y!zw%z!zw1e!z9,e!zw6!sE1Y!sE0d!sE3X!{>0e!sE3W!{>,e!{>'!{@~!{@{FO2S7{O3S7|!z`$|!{CRWO3S7}!sa$}!{CZ!tQ$~Q7~!{C/HO2S80Q80!{C1j!{C{z!{C3fQ6i!{CFfO3S81!{C3!s<$2!{C4f!{C-f!{C/81Q!sk'82Q8!s[$S83!{C1f!z>,f!{C6!sE1!{C4!sE1X!sE0e!sE3W!{b0f!sE3V!{b,f!{b,!{d~!{dN!#F&K6ZO3S84Q4QQ84!zyQ!#Ep+!&Qe$85Q85!zg01t!zgz83!zg3gQ6h!zgFgO3S86!zg3!s<$7!zg37U!zg,7U!#OG$88!s|'!sy'7UO3S89Q!s|'87!t#,!sB%:!{-%;!{-07U!yb+7U!{-5!sE2!{-3!sE2!{-3!sE2W!sE0f!sE3V!{M/7U!sE26h!{M+7U!{M/O3S8<!#GR~!#GRm!&2^'5wO3S8=Q4QQ!&2d'!#G`W!&1x$1HO2Q79!#Gi4p,1BQ1}!#Gdy8;!{e$g025B!{g%O2S8>O6!s$-3g025cS8?!#Y?$O2ep+03MO6Q7SQ7C!#YR%]fEQ7T!s6$[!|\,7B!|\H7BO3S8@!|\2!s<%A!|\9!|N+89Q!s`'8AQ!|2'BQ!yiz!s%+3!''R&4:!'=2G@f2Q!'rk55lf5!&s%,5!&s%OY!&nde!{T@d!{F0!sraZ!&eE9!#YG[8=!#B;G78!}[2!&d#`!xv3!'IV$4O!'h%&4O2S8C!~7&4!'${+Q1cf3f!+N~&cf4Q5z!zu%4vQ4v!~X&!&c}U!#ZR,!&cn0!#3A%p+02cp+03S!&ci/!'eY$!#3WsB!#<>$8>O6O3Q8?!#3$$O2ef0O6O6Q4|Q7LQ7Pg027:!#gS&!#3G%p+03L!&u3$|Q7MQ7Of5!s1$!#gE&f2!w;,5b!&cn$8DQ4|!']h'f2!$~n$IO2S8E!v|$!&GN$8FO2Q3bQ7hQ8EQ8F!~{~!s%+!'6|3!s+0B!&~Z1!'XQ46P!&~gc!#as$!'B[K!'F<D!'Vta!'Vf%!#Dc$RQ4h!&G%'!tGDs!&C#H!uh%!t0+5w!&H3,!&oYkN!x_91cQ7lf!#kY$Q29f7O2S8G!&z[+!za%5f6O2S8HQ6XO!&oWjN!~d<!&z7&?f@f>p+02fp+03V!&oU~!&oU%3Q6_O4Q6`Q7C!}N$3S8Iei2t2Hj!vd$ti2u1!s1%u!s+$!&sM&8DQ8I!ux-u!s+$!+i4$28VS8J!#3=$!&|}7Q4~g029oS8Kg02:OS8Lg02;hS8M!+i4&2S8NO1S8OO!+zS$N!#47'!&k0&Q!+CI,3^!&k+,DQ3Hg02==S8PQ!'qfU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%f5!']1CS8Q!sIC!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$PS8Rg02>TQ1<Q2_Q1;!'Iq&CQ12Q!'h+,2Q8RO3!#Y0%HO1O3S8SO!,%y$2?3S8T!#B[$1tQ1dQ1AQ8O!,c6,8U!sQ'@PS8Vp!$;$'g02AkS8W!s8'7;Q4=!,c7$8XQ8X!sI%CGS8Y!$<T&Q1tf0!#C{$!&q\$4~Q8KQ1:f0O2S8ZO1Q1dO3Q1\Q8Xg02D\S8[Q1:g02E;Q8NQ3!+P&&S8\f0O3g02ERQ8LQ1:Q8L!,-<&2En!++0$i2v1!%M,$vg02GDQ8LQ!#Et'Q3DQ8Lg02Gap!,0K'Q3NQ8LO!,,G$4S8]O3O2S8^O2i2w2w!ss%wO!$>?,!$Bd%p+03JQ!#GW$`!#GW9!#G-3a!#G-8a!#G-+!wo&Q!wj%a!wj&!wZ&Q!wU%!$LA%!wP%a!wP%!wH'Q!wC+b!wC'8!&Xm&!u=2!tf-b!tf9b!tf;b!tf8b!tf/b!tf;c!tf?!$Yc%f0!tj,d!tj9e!tj;e!tj8e!tj/e!tj;f!tjA!tM-f!tM;f!tM8f!tM/f!tM;g!tM=!$s>%!+fD,3h!tQ;i!tQ8i!tQ/i!tQ;j!tQ?!t/'j!t/8j!t//j!t/;k!t/;Q!%7Q$f0!t3&l!t38m!t3/m!t3;n!t3=!so'n!so/n!so;o!so9Q1OfW!tz%Vp+040!ss-41!ss:42!ss;!s`'2!s`;3!s`7Q1Of[!tS%!sd$4!sd;6!sd8!sQ87!sQ5Q1Of_!t5%!sR19!sR/!s@0:Q1tf1!#8F71O2S8_!#8F/Q8[Q1:Q8\f1O3Q!#7$$Q1Ofc!tC%!s{'<Q1tf3!s{84O2!sx:4!sx-!s]45!s]<5!s]&Q1Ofg!%cN&!sa/7!sa<8!sa+!#34+4Bg02IAS8!'Dt$!,AG-t!so$!#=?,a!#5>0!sa$JbS8b!sa4d!sa%!s<18U!sw1O3S8cO4!sv1LAS8d!#Yi'MaS8e!#?8&aO2S8f!ta1g!%\f$OfkO1fE!sq,DQ8`Q!u#4EQ8bQ!tB1EQ8dQ!sm'!sQ-F!sQ5F!sQ'Q1Ofo!#5G/4H!sU5I!sU,PQ7;Q1<Q1<!#@$&<O1S8hQ8hQ!$k=F!sz+Pg02O8S8i!vz&8ef5!w/+8PQ45f4O2!w?+f3!wL-f!wY/f1!s3/0!vs1jO3S8kO3S8lO3S8mO3S8nO3S8oO4i2x2w!#dc$xO2i2y2w!%Q3$yO2i2z2w!}Q%zO2i2{2w!%Po${!}g&u!s-&!%,X%!~E/1\Q5eQ8ZQ8QO3S8p!|k,Kg02PYS8qf0!+HO$|2bl!sm$|!%|Q7!vK+Lg02R8S8rQ8kO4i2}2g!+I0$}O2i2~2g!+tO$~!#64&s!yY$!wp/!whVRQ8iQ8oO!vA+!v;'!v5'!v/<!tGbS!tGY!wN3!w@/OQ!w;'!w5GPQ!w0&!w&'!v|1w!%m7&f0!u[]U!u[S!t6ZVQ!|q/6O1Q8nO3!tEK!vr?S!vrPT!vrA{!vr-!uYSX!uY08!uYL!t4QY!t409!#4Z15O2Q8m!#LN$!tFA!vq?W!vqPX!vq@p+01@!zh/!u]I[!u]0;!u]27!u]F!t5H\!t50<!t528!#8H-4O1Q8l!$6'%!tD:!vs?[!vsP\!vsDD!vsC!sr+^!u[0>!u[2:!u[/6!u[@!t3?_!t30?!t32;!t3/7!#;p-3O1Q8k!$9|'!tB2!vo?_!voP`!voDH!vo:!si+a!uY0A!uY2=!uY/9!uY/5!uY:!t16b!t10B!t12>!t1/:!t1/6!#?}2!#?Y$s!tC3!vn?c!vnPd!vnDL!vn1!s`/!uZ-D!uZ2@!uZ/<!uM/8!s3/4!uZ+t!uZ,!uT?f!uTPg!uT?!t3=g!t3Ph!t3;!v_&PO1f0!t:<i!t:8!sQ8j!sQ2!tc?l!tcBT!#;h-!t84l!t8+Q!#EY+_Q8QO3!sK,mQ8qf1O4!tU>50!tUBX!ys/!t5%KQ1:f3O2!t<150Q8qf4!t<A3!t<<!s[>4!s[9!to&\!&=t-!s_16!s_3!sJ67!sJ$s!sJ'!s{&`!s{'!sN+9!sN$tO4Q!$7:-23O2S8u!y[$f2f1g02SYS8v!vI0AO2S8w!vL%!#RP+wO1S8xQ3oO3S8yQ5!sW$1]!s`%O1Q4~!sS%O1Q5eQ5eg02T@!sf+f1!sI$f0O1!s|%5ef1!#fJ%T]!+n>%!#LM$!+n9&8zQ8wQ8x!'jN%8x!x0$Q3o!s7&3oO2S8{O<f=O4Q8yg02U@S8|!u<&BO2S8}O!'sY$a!u9$}!#j5$!sH'vO2S8~!sH0!,98%!$9s~!$9s$3!+JJ06:!s/&5i!+J\01O2S90Q!,:g$!+J`3!$:_>!$:Z$f7!$:X$2!s=4!$:]$!,:[8Bf4!$;C,!$;O-!+lhl!$8X%!,8-h!+;w,1xO2S91Q!+;lqNQ4QQ9!+]6t!+:2M!sz@!+MA$X!sr4!wIFR!$<p~!$<p55O!$d%&7!+,U$3!+Xm$!$<z$1cQ8Hf!,NU1!$<jbtQ23!#qQ51}fBfCfAp+03ip+03jp+04Fp+056!$<exi305cstr0pB2130i314cst!w1$31i324Hbl!sB%2O3i333Hk0pB0133i342!s2&!wN%!$<}'u!$<}/34!$<}%4|!#tG$1d!#tGI1!#ps+S9!#`2/1d!#m|0S93Q1!#lv%1d!#ki,S9!#kl+1d!#j-,!s3$!#h;61e!#h;4S95O2S96O2S97O2S98O2S99O2S9:O2Q!,24$7Cp+05;!u-,!#D1&!#d2$!t|$!#dI5!,Ui+!sB,J!sK38O!#dn2O3O3S9!t<$Kp!+>@&Xp+01N!tK$4~Q52O1S9<Q5W!{D%!s>$9<O2S9=Q1}!{['!wS%RQ17O1S9>O2S9?!sE%!+2i?9=Q9?Q!,&_^5cp!,$H&5hQ9<Q9>Q5dQ!,%_KfQ52Q9!+_G&9>!,%G$!+4I%6\O<Q!#?-1?O2S9@!#bE$9A!#?1+9@O1S9B!#?1$9C!#?1?8zQ9@Q9B!tD'B!#>C'8{O<f;O4S9DQ9C!#=l+@O2S9EO1S9F!#=o+9!%9t$9G!sN,tO2S9HO1S9I!sN-H!sN%J!#>B}!#>9190!+sT&8Q49O3S9K!#=~O@!#=B/!+Q;,!#=q+!#>2%4!$Qt+!sY-!#=_F!+pEhZQ62!+@8%m!$PeJp!#:hH!$x71!z[$!t81!#:wX!x#0!$PD$3!#:\'1f4!+A2%!$\@'3!tI$f4!#:\9!#:P7!$P&6!$O}$Pp+04Dp+04Hp+054O!,BY$!#:1qpB21!,C$$!,Bu$32O4O3!$P#$!#52&6oQ9;O1!+7c&4|Q92Q9:g02Ue!#7,125p!%pT&X!$[r$93Q99!#7\5!#9J-p!-PB&!#6W,!+~9,~Q8RO1S9L!#6\'!sC,9LO2S9M!$\^$9N!wm$y!#6PFMQ2y!#6Pa!,$555|Q9LQ2x!#6ZQ8RQ2!#LY&2x!#6Z4!#5<$9FQ9GQ9IQ!#4P~!s%&3!,${3!,`~%2W@!s-&i!sQ$B!$8C%Q6:O3!#L6+9K!#KzS!#4]/3!#L$$6!#54B!sa66Q4B!sa26!#5S+6!#5SP!#4#@O!vI$9O2!#IJ+6GO2S9O!#IMg!#JC$FO2S9PQ6w!#5?+9O!$`&K!t0@9PQ4QQ!,&WK!#8Xa!,#T%!#8M~!|N'!#8M6!#LLdQ!#335cQ39!#LC$\Q1]f5!#8j$6!tR$1cf6!+~s-68!sP$!,WD'6!t{$!#L]G!#LcIf0Q37Q32!#9K7!#4U'p+03Np+03Op+03S!#9_'X!#9_$!#Ljwp!#9_5Q9Ne!#9c&!#8>/6oQ8S!#9h04Q98Q4|!#K\-!$,Q51d!$+O&S9Q!s<0!$+R$S9R!#Jb7!sr%ff!#9{+f0Q8`Q4~Q50O1S9S!#9r+!+p\$1RQ4fO1S9TO2S9UQ9SO2S9VQ6S!#>a&Q9U!,+G$9W!s<$S9X!#:2AVQ9W!#:2b9UQ9U!#GW&UO2Q9SQ1_!#IbR0Q1_!+K1&!u9$YO<OBQ6SQ6S!s>&!uI%Z!#:<~!#:<%!%+Y2!#7g%!+>}H!~|&!s+$!+jH'9T!}V$66!#3/$6T!#4A&!~{:Q9Xf!,]]$!{|~!{|+!yT%8`!yj$Q23O2!|4,!zR%6oQ8a!|-1QQ9R!{?8bQ8cfb!{?1b!{?$1O1S9[!{?,6IQ9[O2S9\!{+/6!,VF$6O1S9]O2S9^!xi&_!{4B\Q9^!{4c!+yM$6NQ9[Q9]!{+S1Q9!,V3%Q9]O2O<S9`!{++!zy~!zyy7{O!,<p&!wO%a!z|L_!z|~!z|:b!yb$!z|3b!z|'c!z|-!zs6dQ8gfa!zs1dQ!,ee%!-#/$9b!#795!+zD2CQ6=!sT%c!$XT,9dO2S9eQ9bO2S9f!#7Z/e!$Wn,9g!{Q&h!{QBfQ9g!#7_ceQ9!,\=&9eO2Q9b!tY'!{^R!vB&!sd+!#7n%!uM'!#7p,!#7e~!#7e~d!,Ed-!uN+3S9i!{wJh!{w~!{w:d!z,$!{w3d!{w'g!{w+!#K]$|!#dv,97!|37!s{%!zl-j!$%i,1Q3DQ1<Q8f!s/7NQ1<!#ca'!$`s-9kfz!}+09j!z+$!|D$l!}#,9gQ9lO2S9m!|K0g!t]$!/Ev'9nO2S9o!|S&p!|SBmQ9o!|SdgQ9g!|S'gO2Q9lQ9n!|NR41Q9n!sk'n!|?~!|?}9!+eT&!u6$!#8uJp!{|~!{|99j!y^$!{|2!z3%6oQ9k!#@s/!#mc+9!%9>$!$HY_1j!$HYXS9q!$1f?1e!$0#1S9rO2S9s!tZ?f!$+e8S9tO2S9uO2Q7!}t$9qf[Q7D!ueWi!$5x/`!$GSQfW!&:,G!t<+h!t<0_!$761[!$E$KfS!tF?!t=+g!t=0^!t=2Z!$8M-V!$BQEfO!tD6!ws/!t;-]!t;2Y!t;/U!$9U-Q!$?|?fK!tB,!t9+e!t90\!t92X!t9/T!t9/P!s3/L!$:u%!tH3fG!#B[7!t?-[!t?2W!t?/S!t2/O!s3/!-w^-fG!#vK4O3O3S9vfF!#Ch0iQ4~Q53O1S9w!#Cc6SO1S9xO2S9yQ9wO2S9z!#9u/y!#D1+!#C}$O1S9{O2S9|!#9z%}!#9zAzQ9|!#9zcyQ9y!#95&yO2Q9wQ9{!#L&R3Q9{!sk'{!#C;~!#C;~!#C;/x!#C;,!uI$!#:5J}!#C3~!#C38i!yv$!#C32i!#:5&v!#C3/!s$'Q4|Q9sQ9uQ7DQ8XQ9rf?!s:$A!#8j+dQ8qf?O4f;g02XJS9~!}65qf?f:!|$,Q6pQ5eQ8QQ5e!tX'qg02YiS:!#ZF$!-#c%!$;I%Lf0Q8qQ!sB'Q8QO1S:1O2S:2!#MI;!#M6&S:3O2S:4Q:2O2S:5!|n/:4!s{&3oO2S:6O2S:7!|g%:8!|gA:5Q:7!|gc:4Q:4!{z&:4O2Q:2Q:6!s|9:0!s|E:!$/k&!sy%!-,%&Q5aQ:0!$?<%!#=[&K!vy%Q1_Q1_Q9YQ:1Q3o!#rER!$$J'OB!~,~!~,~!~,,:3O2O3g02ZFS:9!sA$6!#ow&o!%g%$!~=I:8!~=~!~=:q!{E$!~=+9@f;O6!#N8%!#<r$9tf6!#<}8r!#:x+7!#<F&!#C<%f!#h%8!sX-!$SX3!$pt-::f1!#;W0rQ!#`--!#X452!-;M/S:;O2S:<!#`U$:=!}s0<!#[|$:>!}h&?!}hB=Q:>!}hd<Q:<!}h'<O2!#`U%!#_l~!#_l~!{d-;O2O3Q!#_iL:?!{L~!{L:r!#_i7r!#:c%::!#:c3!#:V&5frQ4|!#:S-1tfr!${~7rO2O1S:@Q1dO3S:A!$zj2r!$zj%S:BO2Q!#;451tfrfn!#;401]Q1d!w6$!u%$1t!#9n$!$OM,Pp+01N!s@+Q1dO2S:C!$%_~!$%_,3!%t&=!$58_R!$58;!sfH!#7-11d!#7-+!#{R,!%twNc!+z}%!,Yy,1Af1Q:C!$4k$!#z84f0!,MZ%+03g!,#^xp!{Z53Q:@fjO6!#U~$:AQ:Bfjfi!#B|-!s$%i353IM!so$35i362J!yg$3!#~2$}!#>4$n20010!s#$12112I!uZ$012Q!s+$~!sL+1!sL9i372J2!s~$7i383H!${O$38!s_'1!t,%1012!sh&!t,-|!t,21!t,3!sl+!tM-!sl/i392J1!t@$!$$G$x!sxC!s+$y!sLHz!sLH{!sLCi3:2jj!tr$:!sxHO!v4]i3;2C!xU%;i3<2C!wa%<!wT2!vf6=2C!vf%=!xa7!s/%Q1OfjO1ei3>4Hwsf!sV$>i3?3H!%CB$3?!sc=!t7'@2WS!sR$@!sRC!s+$w!z@EA2SJ!sx$A!tLEB3PAD!sS$B!sSEC2SC!sR$C!sRED2SH!sR$D!zrEE2SK!sR$E!s~EF2H!t~%F!sR=i3G2D2!~G$G!~f5!s$=Q71Q6{Q2f!$`X~!$`X946Q5}!$;;I!,t226O!$:Q/!$_^,!%t&0!%t<$O!$I,D!,plC!-'#b!#;='>O!$_Sm!,qk%Z!srg!tq%5oQ!-q-%!,8'+!v:D!-,<a!-o\,5o!%vJN!,s?,!-nO\77!#FN'!sS?77Q4UQ!-nA;!$aA~Q6Sf6!-;T,f2f7!$aC%!sC%3!$a^-!-lQ19!sB+8!-lN$:DQ1Af9!-;t&1cf8!sK%!&Gb$aQ:D!sc%:D!-l;V!s+%!$bPO!%x?5!,Bp%!$OD+!,O`$cp+0!,Oo$kp+02op!&+=3!#BE$!&+=r!v:+2f!v:%2f!v:&eO2O6Q7=g02ZiS:EQ3L!#O7~!#O76!-w1\!#Wh$LO2S:F!{kH:F!{k2!#Oj;!vP+3L!vP%3L!vP&!#P&x!$+#&aO2S:GO3O6i3H3MU!#;[$!,PA%i3I3ST!s9%I!s?'013Ii3J3MI!#Aa$J!#<U'!#F79i3K3WM!sS%K!#C06!sS/!sL$H!#>P1!sL4fp!,Po$0!#FpE!s+$p!#AKB!s+$S!sLHT!sLHU!sLHV!sLHW!sLHX!sLHY!sLHZ!sLH[!sLH\!sLH]!sLH^!sLH_!sLH`!sLHaO6Q2b!,Wv,2sQ:EQ2`!#4e~!#4eu!#aQ2!-T~:!sA$5!0Ta1!s$3S:HO2S:I!#5[HI!#5[S:H!#<A%H!#5[~!#:F-`!#:F%`!#:F&Q:G!#]f%1^Q2`Q1fO2Q1aO3e!#6'$L3FR!#V`$Li3M2RS!s2$Mi3N3_H4pB013Ni3O3FRA!s3$!#QZ'!#U6:i3P3_H!#QA$P!zY2!sS6Q3_H!#6R$!#5X2!sS6R3_H!#Qc$R!t$ES3_H!s3$3S!sSET2_!#8b$T!sR?!#9C$U2H7!sR$Ui3V2H6!s2$!#5X+!v6<W2H5!sR$W!t^EX2!wC&X!sREY2!w5&Y!sREZ2!w4&Z!w4E[2!w3&[!sR?!v2%\3Q2!sS%\i3]3Q2!w@%]!v4E^3Q19!sS$^!u5E_3Q18!sS$_!sSE`3Q1!wo%`!sSEa3Q1!x8%a!sSEb3Q1!x9%b!sSEc3Q1!x:%c!sSEd3Q1!x;%d!sSEe3Q1!x<%e!sSEf3Q1!wh%f!sSEg3Q1!x0%g!sSEh2Q!x/%h!sREi2Q!x-%i!sREj2Q!x,%j!sREk2Q!x+%k!sREl2Q!x'%l!sREm2Q!x&%m!sREn2Q!x%%n!sREo2Q!x$%o!sREp2Q!x#%p!sR?!}>%q3SF!sS%qi3r3ST!s3%ri3s3MI!s3%si3t3WM!s3%ti3u3MU!s3%ui3v2BF!s2$v!tM$!-':$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$!&FM$k!s+$!%c`$!%c-$!/,3$oi3w2m!t:%w!s8$qo").
Qed.

Lemma sb_ecall_cells : forall (mA : mem), ART_A Σ mA -> vis_rep L (shw P n :: rtA_allow Σ) mA ->
  ps_cells mA /\ thread_cells TCX T mA /\ (exists mm md, rw_cells asegs mA (T + 2872) [C8 mm; C8 md])
  /\ sec_core mA PAB (sec_nres Σ) k /\ sec_pad mA /\ sec_junk mA /\ sec_range mA PAB
  /\ (exists ws, u64arr asegs mA PAB ws /\ Z.of_nat (length ws) = sec_nres Σ
                 /\ firstn (length (sec Σ)) ws = map (fun s => Z_to_bv 64 (s_mb s)) (sec Σ))
  /\ (exists shj1, rw_cells asegs mA (shad P) [CB 512 shj1])
  /\ (exists shj2, rw_cells asegs mA (shad (P + 4096 + SZ)) [CB (Z.to_nat ((sa_msz SZ - 4096 - SZ) / 8)) shj2]).
Proof using Hn HA LOW LOR SPT HG.
  intros mA HAA HV. pose proof (sb_cells mA HAA) as (PSC & THC & TS). pose proof (ART_sec Σ mA HAA) as (SC & PAD & WS & _ & SRG & SJ & _).
  pose proof (sb_shad_stk mA HV) as SST. pose proof sb_shad_geo as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
  pose proof sb_geo as (Q1 & _).
  split; [exact PSC|]. split; [exact THC|]. split; [exact TS|]. split; [exact SC|]. split; [exact PAD|]. split; [exact SJ|].
  split; [exact SRG|]. split; [exact WS|].
  split.
  - apply (stk_CB mA (shad P) 512); [|lia]. exact (proj1 (stk_split asegs mA _ (shad P + 512) _ SST ltac:(lia))).
  - apply (stk_CB mA (shad (P + 4096 + SZ)) ((sa_msz SZ - 4096 - SZ) / 8)); [|exact H3]. rewrite H2.
    exact (proj2 (stk_split asegs mA (shad P) (shad (P + 4096 + SZ)) (shad (P + msz)) SST ltac:(pose proof (Z.div_pos SZ 8 ltac:(lia) ltac:(lia)); lia))).
Qed.

Ltac sb_sfp_pre := pose proof sb_shad_geo as (Hh1 & Hh2 & Hh3 & Hh4 & Hh5 & Hh6 & Hh7);
  pose proof (Z.div_pos SZ 8 ltac:(lia) ltac:(lia));
  unfold i_sec_mutex, i_sec_nres, i_sec_sorted, i_sec_bylog, i_gstat_alloc.

Theorem sb_notfirst : forall ms, bpre Σ mX B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A F fc n lo P tr tb j0 ms ->
  k < sec_nres Σ -> evt asegs smid ms.
Proof using Hn HA LOW LOR SPT HG.
  intros ms (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & mA & -> & HAA & MIA & WMA & CLA & VIA & FRA & SAF & MODF & STA & MMA
             & PGA & NMA & AFA & TRA) Hk.
  assert (BF : bfacts mA) by exact (conj HAA (conj MIA (conj WMA (conj CLA (conj VIA (conj FRA (conj AFA TRA))))))).
  pose proof sb_geo as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16 & Q17 & Q18 & Q19 & Q20 & Q21).
  pose proof sb_obj as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9).
  pose proof (sb_ecall_cells mA HAA VIA) as (PSC & THC & (mm & md & TS) & SC & PAD & SJ & SRG & (ws & WS & Hws & Hwsf) & (shj1 & SH1)
                                             & (shj2 & SH2)).
  pose proof (ART_wf Σ mA HAA) as (_ & _ & _ & (HSM & HN & _) & _).
  assert (Hnres : sec_nres Σ = 0x4000) by (destruct HN as [E|E]; [rewrite E in Hk; lia | exact E]).
  assert (RS : 0 <= B + -192 < 2 ^ 64) by lia.
  eapply evt_cut.
  { exact (secalloc_B_spec (Z_to_bv 64 comballoc_retS) (Z_to_bv 64 (B + -192)) gp t0' t1' t2' a6' (Z_to_bv 64 8) (Z_to_bv 64 n)
             (Z_to_bv 64 8) (Z_to_bv 64 SZ) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B)
             (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1) t3' t4' t5' t6' F fc mA SZ P PAB (sec_nres Σ) k
             TCX T lo ws mm md shj1 shj2 (conj Q1 (conj Q2 Q3)) Q5 O1 O2 O3 O4 O5 O6 O7 O8 O9 ltac:(lia) Hws ltac:(lia)
             ltac:(rewrite Hnres; reflexivity) SAF MODF STA MMA PGA PSC THC TS SC PAD SJ WS SRG SH1 SH2 Q7
             ltac:(rewrite (unsigned_lit (B + -192)) by exact RS; lia) ltac:(rewrite (unsigned_lit (B + -192)) by exact RS; lia) MIA). }
  intros ms1 (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m1 & -> & MU1 & WM1 & MI1 & ST1 & K1).
  rewrite (unsigned_lit (B + -192)) in MU1, ST1 by exact RS.
  apply (sb_epi mA m1 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a BF); [| exact WM1 | exact MI1 | exact ST1 |].
  - eapply munch_weaken; [|exact MU1]. unfold sb_W, W_1s. rewrite Q4. sb_sfp_pre. sfp.
  - destruct K1 as (HD & ZB & SH & _ & _ & SC1 & PAD1 & SJ1 & WS1). rewrite Q4 in HD, ZB.
    split; [exact HD|]. split; [exact (stk_hdr_zeros m1 _ HD ZB)|]. split; [exact SH|]. split; [rewrite <- Hnres; exact SC1|]. split; [exact PAD1|]. split; [exact SJ1|].
    exists (upd ws (Z.to_nat k) (Z_to_bv 64 P)). split; [exact WS1|]. split; [rewrite upd_length; lia|].
    rewrite Nat2Z.id, Nat.add_1_r. rewrite firstn_upd_last by lia. rewrite Hwsf, map_app. reflexivity.
Qed.

Definition sb1_st (ms : machine_state) : Prop :=
  exists (mA : mem) (mm md : word), bfacts mA /\ sec Σ = [] /\ sec_nres Σ = 0
    /\ secalloc_B1_post (Z_to_bv 64 comballoc_retS) (Z_to_bv 64 (B + -192)) gp (Z_to_bv 64 8) (Z_to_bv 64 n) (Z_to_bv 64 8)
         (Z_to_bv 64 SZ) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8)))
         (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1) F fc P SZ PAB 0 T lo [] mm md mA ms.

Theorem sb_first_A : forall ms, bpre Σ mX B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A F fc n lo P tr tb j0 ms ->
  sec_nres Σ = 0 -> evt asegs sb1_st ms.
Proof using Hn HA LOW LOR SPT HG.
  intros ms (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & mA & -> & HAA & MIA & WMA & CLA & VIA & FRA & SAF & MODF & STA & MMA
             & PGA & NMA & AFA & TRA) Hk.
  assert (BF : bfacts mA) by exact (conj HAA (conj MIA (conj WMA (conj CLA (conj VIA (conj FRA (conj AFA TRA))))))).
  pose proof sb_geo as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16 & Q17 & Q18 & Q19 & Q20 & Q21).
  pose proof sb_obj as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9).
  pose proof (sb_ecall_cells mA HAA VIA) as (PSC & THC & (mm & md & TS) & SC & PAD & SJ & SRG & (ws & WS & Hws & Hwsf) & (shj1 & SH1)
                                             & (shj2 & SH2)).
  pose proof (ART_wf Σ mA HAA) as (_ & _ & _ & (HSM & HN & HNE & _) & _).
  assert (Hs0 : sec Σ = []).
  { destruct (sec Σ) as [|s l] eqn:E; [reflexivity|]. exfalso.
    assert (X : sec Σ <> []) by (rewrite E; discriminate). pose proof (HNE ltac:(first [exact X | discriminate])) as Y.
    rewrite Y in Hk. discriminate. }
  assert (Hw0 : ws = []) by (destruct ws; [reflexivity | rewrite Hk in Hws; cbn [length] in Hws; lia]). subst ws.
  rewrite Hk, Hs0 in SC. cbn [length Z.of_nat] in SC.
  assert (RS : 0 <= B + -192 < 2 ^ 64) by lia.
  eapply evt_mono.
  { exact (secalloc_B1_spec (Z_to_bv 64 comballoc_retS) (Z_to_bv 64 (B + -192)) gp t0' t1' t2' a6' (Z_to_bv 64 8) (Z_to_bv 64 n)
             (Z_to_bv 64 8) (Z_to_bv 64 SZ) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B)
             (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1) t3' t4' t5' t6' F fc mA SZ P PAB 0
             TCX T lo [] mm md shj1 shj2 (conj Q1 (conj Q2 Q3)) Q5 O1 O2 O3 O4 O5 O6 O7 O8 O9 ltac:(lia) eq_refl ltac:(lia)
             eq_refl Q6 SAF MODF STA MMA PGA PSC THC TS SC PAD SJ WS SRG SH1 SH2 Q7
             ltac:(rewrite (unsigned_lit (B + -192)) by exact RS; lia) ltac:(rewrite (unsigned_lit (B + -192)) by exact RS; lia) MIA). }
  intros ms1 HP. exists mA, mm, md. split; [exact BF|]. split; [exact Hs0|]. split; [exact Hk|]. exact HP.
Qed.

Definition eff_pab : SyscallEffect := mkEffect (Z_to_bv 64 (PAB + 8 * 0)) [] [(Z_to_bv 64 (PAB + 8 * 0), Z_to_bv 64 0x20000)].

Lemma sb1_regs : forall ms, sb1_st ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 10 = Z_to_bv 64 (PAB + 8 * 0)
  /\ areg ms 11 = Z_to_bv 64 0x20000 /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 50 /\ areg ms 15 = Z_to_bv 64 0.
Proof.
  intros ms (mA & mm & md & _ & _ & _ & (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & kk & m' & -> & _)).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | reflexivity].
Qed.

Theorem sb_first_B : forall ms, sb1_st ms -> evt asegs smid (nretA ms eff_pab).
Proof using Hn HA LOW LOR SPT HG.
  ltac2:(KReplay.run1z (kr_t_RT_malsec_B ()) [] "#07:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g01i[S10g02\Ff0O1g01jbS11g0000S12g000SS13g0011S14Q!s%1g001VS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g002;Q12Q13Q!sM%=O1S1>O1pB1!t=$?Q1?Q11Q1<!s%$!s/&g00@dS1@g002]S1Af2O1Q!s5$CUS1Bg01E0S1Cg02:OS1DO1g02;hS1Ep,2Σ!uJ$:9S1FQ1DO1O3S1GQ1@Q1Bg00CoS1Hg02]d!sR+0DmS1IO3S1Jg02_>S1Kg00YFS1LQ1;g00YlO2S1MQ!s6'6mS1Np,!sv$7JS1OQ!vE77hS1PQ!vH'Q!s,%R!s,%SO1S1TO1S1UO2S1VO2S1Wp,2gp!t3+A[S1X!vT&YO2S1Z!sA%p,1nO2S1[Q!s8'g00B9S1\!s@$1O2S1]!s?+\e!s<,^Q1[!s?+^AS1_O2S1`!s}+BO2S1a!s5%Q1NQ1Ig00_[Q1YO1O2O2S1b!sC'XQ1PQ!uT-c!t0%d!t,+QCg00JKS1e!w,&O1S1fO2S1g!sj-5!s]%hp,1Fp,2fcp,1PQ!u@'g00I4Q!sh0iQ1IQ1fp,2loQ1FQ1<O1S1jf1f0f2f4OLO2O2O2i202mdpB0120O2i212mm!s4$1O2i222mA!s4$2g00SoS1kg009cS1lg00UBS1mg02`eS1nf2g02b;S1oO2O3f0!zk8!yq$!za'Q!z%&JQ1KQ1MQ!xD+ZQ!wx&]Q!wO&`Q1aQ1bQ1dQ1gQ!u{;Q!uj2!ub'6!ub'!u\'!uV'!to<3!to~!to43f7!to9Q1kQ1lQ1mQ1nf6Q!vx,!t~45!t~~!t~45f9!t~3!t^36!t^~!t^02f0f6f:!t^1!vV0:!vV1!tm$8!tm~!tm04f0f8f<!tm'!tM&9!tM~!tM05f1f9f=!tM%!v40>!v4-Af;!t_~!t_08f4f<f@!t_'!tA~!tA+9f5f=fAOL!ux2B!ux-!tS~!tS%<f8f@fD!tS%!t9~1jf=f9fAfEOL!ud0F!ud-!tK~@f<fDfHOL!#6X6!s/\H!s%$1Q!#A8%@Q1BQ10fSg02cZS1pg02e1S1q!#;t,!#?A$P!s%1!s;/!s//cO1S1rO1S1sO1!s$>2S1t!#=L'fdS1ug00n=S1v!tE$WO2S1w!tM$SO1S1x!#>G$y!#@:0[PO2S1zf9f8f7f6Q1NQ1ig02YiQ1YQ1IO2S1{O2S1|!u?-!s%>:O1S1}!#>1$~!tw%S20!s,%!s4&2O1S23O1S24!#@O'PO2S25!#@O'p,1Pg00FD!xK+O1S26!u8$27!#@v,!sP$Q1XQ20O1S28O2S29!s[,2S2:O2S2;Q!#@o&Q29O2S2<!y_%f5f4f3f2OEp,1F!v3'2fNO2S2=!x/1!x%/QO1S2>O1S2?!wU-2@!zS$g00aPS2A!#@q$2Bf0g00b2S2CQ1lO1O8S2DO3!#G;$4;S2Eg02h0S2FQ1w!{72f!{:%O6S2GfOf0!s]'8MS2HQ1l!s:/;:S2IQ1lf0O2S2J!s;$2iLS2Kf0Q1yQ!yC,2jjO2S2L!s6+lCO2S2!#GL%Q26O2S2N!ut'u!#Db,P!z\%2OO1S2P!w\%Qf1O2O2Q2<O8S2R!t[%<PS2S!t[$!}C&uQ!zJ&TO1S2TO2S2UO4S2V!tv%mZS2Wf0!#8G%@g00EKS2XQ1If!vx$Yg00A?S2Zf1!sl$:O1S2[!x~%\!sZ%Q2Xg00EgS2]!wy'!#Fa$2^f1O2!uM$Q2ZQ26Q2]Q2^Q1N!ss&5!#GK$!st%_g02o8S2`Q1WQ1M!#4=@!#4-8Q1jfKfGf0OE!s~'!s$,i232m'pB0123O2i241k!s3$4O2i253t6!sB%5O2i263t5!s5%6O2i273t4!s5%7O2i283t3!s5%8O2i293a!sb&9O2i2:3t2!s5%:O2i2;3t1!s5%;O2i2<3t0!s5%<!#7?/J!#C]9!#6'rUQ!{j&Q2EQ2GfQ!{-&Q!{=%!s5,J!s+$R!s+$V!s+$!y=+!xg%2_Q!wrcMfI!wr9!wl'!wg'!w`'!wY'!wR'!wK'!wD'!w='!w6'!vg~VQ1pQ1q!~<$!#8%&zf:!#7t&|Q24Q25Q27Q!#5[$!#5P92=Q!#4l%Q2Bf0Q!#4Z'!wk/R!wk1R!wk~!wk5NfJ!wk~;!{l0N!{lj!wz:X!wz8<!wzxT!wz1T!wz~!wz5PfL!wzy!wZuY!wZ8=f9!wZvU!wZ1U!wZ~!wZ5QfM!wZw!|N0R!|Na!wi:[!wi8?f;!wivW!wi1W!wi~!wi5SfO!wiq!wIl\!wI8@f<f8!wItX!wI1X!wI~!wI5TfP!wIo!|+0V!|+X!wX:^!wX8Bf>f:!wXtZ!wX1Z!wX~!wX5VfR!wXi!w8c_!w88C!#47$!w8r[!w81[!w8~!w85WfS!w8g!{b0Z!{bO!wG:a!wG8EfAf=f9!wGr]!wG1]!wG~!wG5YfU!wGa!w#Zb!w#8F!#3\$!w#?6!w#U^!w#1^!w#~!w#5ZfV!w#_!{@0^!{@F!w6:d!w68HfDf@f<!w6?8!w6U`!w61`!w6~!w65\fX!w6Y!vnQe!vn8I!#3%$!vn?9f5!vnSa!vn1a!vn~!vn5]fY!vnW!zv0b!zv=!v}:g!v}8KfGfCf?!v}?;f7!v}Sc!v}1c!v}~!v}5_f[!v}Q!v]Hh!v]8L!~N%!v]?<!~N$!v]Pd!v]1d!v]~!v]5`f\!v]O!zT0f!zT4!vl:j!vl8NfJfFfB!vl?>f:f6!vlQf!vl1f!vl~!vl5bf^!vlI!vL?k!vL8O!}s%!vL?!#Sl$3!vLOg!vL1g!vL~!vL5cf_!vLG!z20j!z2-!v[7m!v[8QfMfIfE!v[?Af=f9f5!v[Oi!v[1i!v[~!v[5efa!v[A!v;6n!v;8R!}@%!v;?!#Qa%!v;Oj!v;1j!v;2!#uF+2LQ2MQ!#ty-2Qf!u@$Q2<O8!vc71@Q!#s}$!sK$Zf2Q!#sm$!sB,2]Q2^!sE%!#sX52!#sX2!wTdffb!wT?!{%0nQ!$:N/!wc'p!wc8TfPfLfH!wc?D!#Zz$!wcOl!wc1l!wcQ4!wcI4O2S2aQ2Zf4!wf:4!wf:4!wfthfd!wf9!wF,q!wF8U!#3B$!wF?!#R3%!wF81!wF9mf1!wF/!s5,IQ1l!#|;$b!wP&1!wP?5!wP1S!sd$!#}c$2UO4!w_&1!w_25O2S2cQ2Zf5!w_:5!w_:5!w_tifef1!w_5!|?0r!|?-!wq$s!wq8WfSfOfK!wq?G!#[I$!wq83!wq/g01a>S2dQ10!t:8X!}O%!t:?!#P%%!t:84!t:,!t0$!y-'qf5O3S2e!y1,!s8$!y1,!x%$f!y1&5!y1?9!y165!y145!y129!#6O$9!y-:9!y-:9!y-tmfif5!y-3S2g!y121!y1&!$Qf$i2=2mspB012=!vs,pf4!|{/!s5,!vp$4O2S2h!vp&4!vp?8!vp64!vp44!vp28O2S2iQ2Zf8!vs:8!vs:8!vstlfhf4!|{7@Q2eQ2g!vy/!{]8ZfVfRfN!{]?J!#\r$!{]86!{]/!~1'!wk%sf7!wk/tf8!wk/!vc$j!wk&8!wk?<!wk68!wk48!wk2<!{]%<!wh:<!wh:<!whtpflf8!wh3!v5,uf9!v5/9O2S2k!v5&9!v5?=!v569!v549!v52=!v5%=!v5:=!v5:=!v5tqfmf9!v51!zjD^!zl%!zj?!#Q8%!zj8:!zj8!wL$wf;!wL/<O2S2l!wL&<!wL?@!wL6<!wL4<!wL2@!wL%@!wL:@!wL:@!wLttfpf<!wL3!u|'=O2S2m!u|&=!u|?A!u|6=!u|4=!u|2A!u|%A!u|:A!u|:A!u|tufqf=!u|/!zHDb!zJ%!zH?!#NB%!zH8>!zH8!w;$?O2S2n!w;&@!w;?D!w;6@!w;4@!w;2D!w;%D!w;:D!w;:D!w;txftf@!w;1!uj$A!uj?E!uj6A!uj4A!uj2E!uj%E!uj:E!uj:E!ujtyfufA!uj,!y}Df!z#%!y}?V!z#%!y}8B!y}8KfC!w%?G!w%6D!w%4D!w%2H!w%%H!w%:H!w%:H!w%t|fxfD!w%/!u:'E!u:4E!u:2I!u:%I!u::I!u::I!u:t}fyfE!u:'!y;D!#WQ$^!y;?!#Ck%!y;8F!y;8!vQ$G!vQ4H!vQ2L!vQ%L!vQ:L!vQ:L!vQsp+01Af|fH!vT,!t~$I!t~2M!t~%M!t~:M!t~:M!t~wBf}fI!t~%!xRDn!xT%!xR?!#AS%!xR8J!xR8WfK!v=2P!v=%P!v=:P!v=:P!v=wE!xB%L!v@'!tu-Q!tu%Q!tu:Q!tu:Q!tuwF!x9%MOE!x5Fr!x7%!x5?!#?@%!x58N!x57!v4+S!v4%S!v4:T!v4:T!v4wI!x0$fP!v4%!tW1U!tW:U!tWwJ!wj$fQOE!wcDv!we%!wc?!#<~%!wc8R!wc=!un%W!un:W!unwM!wL$fTOEg00?F!tW$ZQ1XQ!$fE$o!s_+O2S2p!wi$BQ1Hg00DMS2q!s~-YO2S2rQ1IO3S2s!z,'N!sH-XQ21O1S2tO2!uL'X!$jQ35!$`b$uO1S2v!s2%wO1S2xO2S2yO2S2z!tT+Q26g00G^S2{!ts&3S2|!sE-q!ur$!$g]$}!ti&~!sF/Q1i!sE%30!sE%31!u0+g00K`!uN$p,2loO2S32!uM-N!u:-4Q14Q2vO1S33O1S34O1S35O2S36g00M=S37O2!sq$g00NP!%%p/3!tM$9!t$&38Q!u\$3:!t9+p,1B!t4,!s%,!vQ%8O!$mN1S3;O2!sk&<!sk%g00OiS3=p!$kO$3>!t&/PQ!v\+2S3?Q!t^%!#6D'!$m'C!x'+7!tX3!t\%A!s1,B!t90C!wO0!s@'!wU&D!wU&E!|%'{!y\,!t_B!tk1!$n[$!s$@2S3!{_+IQ1fO2S3G!xX-f!tb$!v7&H!wo'=g00RX!x91IO2S3J!sa,3IQ2o!sa+K!sa+Q1iO2S3L!t0'i!uM923!tx1S3M!ss+NO2S3OO2S3!xA$QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3a!#AQ%pQ3a!#5hC{fwfsfo!#5h>kfgfcf_!#5h7W!#?\7!tH%@Q2sQ3`!tQCp+01@!tV%!tT?o!tV%!tT8[!tT8!tK%@Q2zQ3_!tTGD!tY+!tW?s!tY%!tW8_!tW8!tN%@Q2|Q3^!tWGH!t\/!tZ?!x&$fk!tZ8c!tZ8!tQ%@Q2~Q3]!tZGL!t_2!t]?!yc&!t]8g!t]8!tT%@Q31Q3\!t]GP!tb2!t]>!yo-!t`8k!t`7!tW&@Q32Q3[!t`GT!te2!t`B!y{,!tc8o!tc8!tZ%@Q39Q3Z!tcGX!th2!tcB!z/0!tf8s!tf8!t]%@Q3:Q3Y!tfG\!tk2!tfB!z;3!ti8w!ti8!t`%@Q3<Q3X!tiG`!tn2!tiB!zG3!ti8{!ti8!t`%@Q3>Q3W!tiGd!tn2!tiB!zP3!ti7p!~&$!tl7!tc%@Q3@Q3V!tlGh!tq2!tlB!zY3!tl;D!tl8!tc%@Q3CQ3U!tlGl!tq2!tlB!z_3!tl;H!tl8!tc%@Q3EQ3T!tlF20!tq2!tlB!zb3!tl;L!tl8!tc%@Q3FQ3S!tlG4!tq2!tlB!ze3!tl;P!tl8!tc%@Q3GQ3R!tlG8!tq2!tlB!tq3!tl;T!tl8!tc%@Q3HQ3Q!tlG<!tq2!tlB!ze3!tl;X!tl8!tc%@Q3JQ3P!tlG@!tq2!tlA!ze4!tl;\!tl8!tc%@Q3KQ3O!tlGD!tq2!tlB!ze3!tl;`!tl8!tc%@Q3LQ3N!tlGH!tq2!tlB!ze3!tl;d!tl8LQ3Ng030VQ1@g0324S3b!#O`$6!#R9$3S3c!u5$b!#L\$!s<+d!s<&3I!#Kh52uO1S3eO1S3fO1S3g!#Kl&h!sf+i!s|'iQ3M!s<+j!tV%3LS3k!tV&!#M|%4S3l!sY$!s>+3IQ3hO4S3m!s>%!sO%!s=,n!sU1!t7$O4S3o!sR,!s:+pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3w!#Lf$3cQ3w!x6GMp+02Ip+02Ep+02A!x6B=p+029p+025p+021!x6;i!x68!tc%@Q3dQ3v!tlGQ!tq2!tlBA!tq2!tl;m!tl8!tc%@Q3iQ3u!tlGU!tq2!tlBE!tq2!tl:21!tl8!tc%@Q3jQ3t!tlGY!tq2!tlBI!tq2!tl;5!tl8!tc%@Q3lQ3s!tlG]!tq2!tlB!ze3!tl;9!tl8!tc%@Q3mQ3r!tlGa!tq2!tlB!ze3!tl;=!tl8!tc%@Q3nQ3q!tlGe!tq2!tlB!ze3!tl;A!tl8!tc%@Q3oQ3p!tlGi!tq2!tlB!ze3!tl;E!tl8oQ3pg01>CS3x!#d:+yQ2XQ1IQ1iO2!s1&!s?%z!s4&30O2!$An$!%l\%3{Q3x!#`R2|!sb'!#a',}Q!sk,D!sk3~g01?4S40Q2^Q2xO2S41!#_|%2^O2S4!t\+x!#j=$1IQ2y!sl243!sK'!sY$4g01?\S45g01@8S46!t&%f1O3pB0000i2>2HapB012>S47Q44Q45!si'!t'/!sF$8Q!tl%35O2S49Q!ta+35!ta+36!ta3:!s|&!tL%35!tL,!tF';!tF0!sh0!sF$<!tF&1Np+02R!#ly-!tR,!sC%S!sC0!vD&]!sc,!#r#,S4=O2!t{1!tx0!sW%!#q#,S4>!u23!vO1!t6$4>!s|012>Q3x!#mA14?!u''!#mw+4@!s:'!sH$A!s{'r!vn3B!v+%!tk$!uw-p+02V!uj1p+02W!uZ?p+02X!uJE!sM$!uL4!zh&[O2S4C!wN,2[!w?2!sH%!{V34E!w302[!y,5F!tX0!sh0!sF$GQ3x!#oJ+4H!u~&,1PO2!|x,2}!tH3Ip-0!$gl&!s%0g010>S4Jg01@\S4Kg01AHS4Lg01B4S4M!sI%B]S4N!s1%CFS4OQ!s%7g01CeS4!%U]$4!%u|$4RO1S4S!s2%TO1S4!x-$MQ1HQ!sx$Q4T!s73Q!s73OQ!s{$2!s6'PO2S4VO3O3S4WO3O3g01DDS4XO2Q1FQ4KO1O3Q1C!s0$g01EPS4Y!s`$Y!u:%EnS4ZQ1Hf3O2S4[f7g01FLS4\Q1HO1O4f1Q!sW-Q!s>&f7!s6'!sb$7O2S4]f6!sE'O4O4f2!sI05O2S4^f4!sI,S4_O4O4g01FjS4`!s<$g01GHS4ag01GlS4b!s;'HWS4cg01I6S4dQ4dg01IVS4eg01J6S4fQ!sQ&Q4cQ!sG$Q!sB%ZS4g!u^%KES4h!s1&hS4i!xa$PQ3eO1S4jO2S4kg01LKS4lQ1H!yj&m!vn$LnS4nQ!sY+!~l'o!u2$MUS4pO7Q2AQ4dO1Q4a!tZ7Q!tq9Q!tl$Q!tA%1IO2S4qg01N5S4rQ4kO4Q!t&j3BO2S4sQ!u>+2>O2S4t!t0&S4u!t3ah!s+$!v@%!xX$v!tG';O2O3Q4ng01N\S4w!tb,!#:B$xQ13Q2wO1O3S4y!t^+z!ukf2oO2S4{Q4r!uk'vO2!t0+|!t0Bg01O?S4}!tLVq!w-,1c!tA-~g01\?S50!sc7f9O6S51!x]c!wP/6O2S52Q4mO3S53!tc$!sE%!wd'!&'j2PQ16O1S54!#vv,55O2S56O3!zLhoQ4nQ52!sr4!w,]!uH2UO2S57O3S58!t3'!sl@58!y6$!zV%xQ1;!u_+O7O8!s$1g01Oc!sr,eO2S59g01PEf0f2g01Q7S5:g01QQS5;g01R1S5<O2Q1BQ!s6%Qf0f2O2Q5<O3dg01S=!u'$If1O3O4S5=i2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1pB012Bi2C4__x!$pL$Ci2D4__x3!s4$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__x6!s4$Gi2H4__x7!s4$Hi2I4__p!t0%!#<%;Q2XQ1Nf6Q28O2!%gy$ZQ1If7!#Gk$3Bf7O2S5>!sN&3Q!$'/'Q2ZQ2of8!#|b%i!$[|$!sL$8!$#b$!s~$5!$kz%Xf8f9O!$,b'I!sN%!xd%?!st%5?Q4D!#A,2!s+J12B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q2Zp+02[!#A+$1f!$'1,!#C`%!sE$!$Ci$38p,1Bfmfqf}p!$65&np+027p,3LOR!s+$WO@i2J7__arith!xT$Ji2K7__sat22!s7$Ki2L!s7&3!s7$Li2M!s7&4!s7$Mi2N!s7&5!s7$Ni2O!s7&6!s7$Oi2P!s7&7!s7$Pi2Q!s7&8!s7$Qi2R!s7&9!s7$Ri2S!s7%30!s7$Si2T!s7&1!s7$Ti2U!s7&!tx%Ui2V!s7&!tx%Vi2W!s7&!tx%Wi2X!s7&!tx%X!xJ-!#FO&V!x@&g01daS5@!z3$!}i$2EQ2Ff0!$7N1!%rz'p+03Fp+02JO3i2Y1z!{,$Yp!#]E$Vg01cCS5AQ1Vf0O2O6!sv%Q1V!sw;S5Bp+03Ep+02IO3g034fQ1lg036=S5CQ1!%}C,z!$9R@!#Q~%!%}F&g037aS5D!%u@'!t?$4S5EQ2!$bR$!u>$g039=S5F!$:8>3!tr$>O8OG!#Sv@!z<$jp+02fp+02b!#SvA^p+0!{X%Vp+02R!#Sv:!$G1,S5Gg03:Y!$R]&|O2S5HQ1Fg010^S5IQ1<Q1CQ1>O1O2O1Q4JQ!s;&<O2S5Jg01_CS5K!%93%5H!%w0&4O2O4Q1FQ5JO1S5LO3Q5L!t#$3;WO1!s@$IQ1<g01[<S5MO2O1O6O2g03<O!wn-!u~9!x#F!v/6!x;+!u|%!~c+!x>+!&&`&p+02N!ws0g01U?S5NQ!$>h$2sQ2zO2p+01aQ5N!s6%p+01]p+01YO4O4p+01Qp+01MfOfKfCf?f3f2Q5:!#Fd$V4S5Og029oS5P!v\$j!uy$2Q3yQ3{Q3|Q3~Q41Q43Q47Q48Q49Q4:Q4;Q!#Sx'4=O2S5Q!#OD+4>!#S]7V!$B=0!#N-/5R!#S]5!$Bn,S5S!#Ob35T!#S`55S!#Q:2S5UQ4?Q!#Rq-WO2S5V!#Rt/X!#Rt4Y!tt5W!#Rw2Z!td5X!#Rz8Z!tf5YQ4CQ4EQ4FQ4GQ4HQ4I!#NM&!#NK&!#Lw&Q!#Li%!#@{Gq!#@b&59Q5=pB212?!s+$@!s+$!#V4&1IO2f!#7J$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!yYH5QQ5RQ5TQ!wl+5VQ5WQ5XQ5Y!#Zq&XQ3fO1S5Z!#Zj-!s4$!y|/5ZO2S5[!#ZL=5Z!#Wn?!sb0!sC$!werh!wk'!#K@$t!#Ld%!#E/,3!u`$!#Gm+!x0?N!uq$tO2S5\!u2$!x;~Xi2Z!#<o%!#>X$Zi2[!s7&!#>X$[!#3Z$Q2q!te'!#4G$jp+01fp+026p+022!#@^&1ep+01IQ2dQ1HQ1V!#DN$!#A;$1uf0!#vM3!&72,S5]O!%7f&Y!y}g!xV5!#F1$!x\3!#WQ,2O2f1!#WN,5^!xs,!#NQ\vQ4mO!#NC-!#Nb$4!#5]'_Q56O3S5`!#M33!t+@v!#Sc$b9S5a!t=,5_Q!#Lt$b!zQ&!vv$!z;'S5cO8!z@;!#Jj$!#Jb$Q!#IT-0!#H^'1!#H^,1Q1uQ!%=t$UO2Q!x-'!#Gw2f0p,1B!#;C$,3LORO!#D?$!#4Nx1wQ!#C\$!vx$dO6!zK2f0!#iV%!y}-!yw/!z1&!y}b!yz3!yt$!t`$e!yhDz!xmI58!yh$!#Y/&!xDC!x;/!#NA,!s8$1!x/%!#lf1B!x#&+01LO!#IK$!wy}dO6p+02:OkQ10Q!#Gu_Q!#G^0KQ!#GYACp+03?O8f0OH!%_99!s/~!s/4!%J`0@g00V^S5fg00X2S5g!v71f>f=f<!v=&2<f;f:!&EK&f5!vNA!%dT$f1OOp,1Fg00`8Q1MO1S5h!#IH&!%FL,7S5i!%B/'5Ep+02!%q=0!s81!$T|$!&@:/wO4S5j!wSCSp+03Of0O9!#E#$O!%QT2!%tr=i2\3a7!&<o$\!s=&9O2i2]3a!&>0%]O2i2^3a!&>0%^O2i2_3a!&>0%_O2i2`3a!&=y%`O2i2a3a!&=y%a!sy&!&9y,!s-$!&>&+f!#yV$1!yT~!yTQBQ!w|4]!w|4!%qu1!wjEUp+03Q!wjY!wc3!w\'!wU'!wN'!wG'!w@;!w$~!w$PCQ5fQ!}L4?!}LjQ!}B9!xA2^!xA4^!xASVp+03R!xA~!xAD!|S,6!|S~!|S@!xH1E!xH8A!xH~!xH5`!xH4`!xHSXp+03T!xH~!xH>!x0~!x0GF!x08Bf>!x0~!x03a!x04a!x0SYp+03U!x0~!x0<!}J,:!}J~!}J7!x71H!x78!%~G%!x7~!x7/c!x74c!x7S[p+03W!x7~!x76!ww~!ww>I!ww8!&#P%!ww~!ww/d!ww4d!wwS\p+03X!ww~!ww4!}$,>!}$~!}$-!w~1K!w~8!&$Q%!w~~!w~/f!w~4f!w~S^p+03Z!w~~!w~-!wf~!wf5L!wf8!&%Z%!wf'<!wf~+02g!wf4g!wfS_p+03[!wf~!wf+!|^,B!|^~!wm3N!wm8!&&[%!wm'>!wm~+02i!wm4i!wmSap+03]!wm~_!|M{!wU1O!wU8!&'d%!wU'?f;!wU~2j!wU4j!wUSbp+03^!wU~!%'0+fF!|<w!w\1Q!w\8!&+e%!w\'!&+S$!w\|l!w\4l!w\Sdp+03`!w\y!wD~R!wD8!&,n%!wD'!&,\$!wD|m!wD4m!wDSep+03a!wDw!{r,J!{rn!wK1T!wK8!&,V%!wK'!&,D%!wK{o!wK4o!wKSgp+03c!wKq!w3uU!w38!&,C%!w3'!&,1%!w3z30!w33!s8-!w3Jhp+03d!w3o!{P,N!{Pe!w:1W!w:8!&+d%!w:'!&+R%!w:{2!w:42!w:S!s'$f!w:i!vzlX!vz8!&/L%!vz'H!#3E'!vzx3!vz43!vzSkp+03g!vzg!{-,R!{-\!w%1Z!w%8!&&p%!w%'!&&^%f:!w%y5!w%45!w%Smp+03i!w%a!vic[!vi8WfSfO!vi,K!~j-!viv6!vi46!viSn!~m$!vi_!zd,V!zdS!vp1]!vp8YfUfQ!vp,M!&`/&f9!vpw8!vp48!vpR40p+03l!vpY!vXZ^!vX8!&-;%!vX'N!~7/!vXu9!vX49!vXS1!~:$!vXW!zB,Z!zBJ!v_1`!v_8\fXfT!v_,P!&_d&f<f8!v_u;!v_4;!v_S3p+03o!v_Q!vGQa!vG8]fYfU!vG,Q!}\/!vGB5!vGU<!vG4<!vGS4!}_$!vGO!yx,^!yxA!vN1c!vN8_f[fW!vN,S!&_A&f?f;!vNB7!vNU>!vN4>!vNS6p+042!vNI!v6Hd!v68`f\fX!v6,T!}%/!v6B8f4!v6S?!v64?!v6S7!}+$!v6G!yV,b!yV8!v=1f!v=8!&0k%!v='!&0Y%!#7{$!v=B:f6!v=SA!v=4A!v=S9p+045!v=A!u}?g!u}8cf_f[!u},W!|N/!u}B!&sa$!u}PB!u}4B!u}S:!|Q$!u}?!y4,f!y4/!v+1i!v+8efaf]!v+,Y!&[v&fEfA!v+B=f9f5!v+QD!v+4D!v+S<p+048!v+9!ul6j!ul8!&3I%!ul'Z!{s/!ulB!&r0&!ulNE!ul4E!ulS=!{v$!ul7!xj,j!xj%!us-l!us8hfdf`!us,\!&[R&fHfD!usB!#SA$4!usOG!us4G!usS?p+04;!us1!u[,m!u[8ifefa!u[,]!{@/!u[B!&pW&!u[41!u[<H!&d=/!s81!&d6$!&c`-1wO4!ujC@!{R$f1!uj,!xW,n!xW%!ut$o!ut8kfgfc!ut,_f[!#5>+!utB!#P~%!ut53!ut0!&b8$!tJ7lfhfd!tJ,`!yw/!tJB!&lw&!tJ4!&bM+7!&bM+!wA%Lf5O3S5k!wD0L!&bS'f!wD,5!wDMD!wI$f5!wD'S5l!wG/1!&`>+b3ms!$}h$b!te0K!&`B/!s81h!tb,4!tbMC!{q$f4!y$/@Q5kQ5l!th+!wW8!&7'%!wW'!&6q%!#5G$!wWB!#OW%!wW56!x{/f0!un,N!&^E/p+03O!&^H'j!un,8!unMG!us$f8!un'!t'0P!&\>'k!t',9!t'MH!x\$f9!t'%!vfA!&6-%!vf'f!vh/!vfB!&b2&!vf4:!vf3!uO'R!&ZA'l!uO,<!uOMK!vY$f<!uO'@Q!&X&%!&WT-!soGL!vE$f=O9!v>Cvfrfn!v>,j!v@/!v>B!&]^&!v>4>!v>3n!u;,@!u;MO!v1$f@O!%-o&!&SQ-!sgGP!v%$fAO9!uzA!u|$!uz,n!u|/!uzB!&Y8&!uz4B!uz3!u3$C!u3MS!uy$fDO9Q!%'w15D!%'w&iQ1IO4p+03]fFO!%4X$Yf=Q1V!$f}$p+01D!%'^&5D!%'^'!s^%S5mp+03\fEO3!t21!&Mp,f0O!%5J$Yf2!s~0E!s~%!sQ$F!uM&VO4g03>6p+04ZfGp!&%7+!&/e&!#:t-p+04Ng01m1g005QQ1VO1S5n!sc$p+03^fGg01nMS5oQ5BQ!s@/!$iE%!%35+Hg025cS5p!%%w&HQ1HO2S5qQ5K!$l4%1u!u7$]O2!s1&1xO2S5rO4S5s!s^$!sS,!vF%Np,1Pf0O2S5tO4!sI2!sk&3hO2Q!sk%u!sH2g00e3S5vp,1PO1Q1NQ!s2,XQ1~O1S5wO2S5xO4S5y!t-35vQ2:O1S5zQ5vQ5tO1!tR6N!yH$X!%?k0!s%$3!%?l,!$sa${O2S5|!sZ:!s/'3!&8G%S5}!sb/~O2O4S60!uY42LAS6!uS$6!uM%6O1S62!sU%3!t~4!tM%|Q1Y!sH%!uH6g02JbS65!%Ty$66!t&$!&~B$8O1S67!s`%8!tY5O8S69!sU$9Q1XQ3gO1S6:!sU%;!sU5PYS6<!sU$<Q5w!sM%=!sM5R8S6>!sM$>Q!tK'?Q1FQ5qO1S6@O3!s$/S6A!s3,!yl73?O4S6B!x\5!y1&5vQ3?O1S6CO4S6D!sN&!w@4!vf$_!x51r!wv+6EO2S6F!sK3!xB'S6G!u>%H!s|4i!&>T%!%3#$S6I!sH338!~G$S6JQ6@O3S6KO3S6LO3S6MO3S6NO3S6OO3S6P!#L]%Yg00cPS6QQ!#Iv%!u3$5xg00fGS6R!#5Z,!x`$SO2Q5zO3S6T!sX1zQ6R!},$uQ2!%Ab$!sa+O2S6U!sf&VO2Q6CO3S6WQ1!%;S&6VO2S6!%;d&37!w7+O2S6Y!s=&6Cg00gAO2S6Z!tI,6C!}r06R!#4#,!t?$[O2O3S6\!t9$XQ3AO1S6]Q6[O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dQ1@Q6TQ6cQ!#4k%qQ!#4<'!y<,!#3a'!#3+4zQ!y@%eQ!z806PO2S6ff0!t+&1@Q6WQ6bQ!s:%!s1$1@Q6XQ6a!s:&!s1$1@Q6YQ6`!s:&!s1$1@Q6ZQ6_!s:&!s1$1@Q6\Q6^!s:&\Q6^g03?T!x;/g01=RS6g!vN3hQ3}Q!%`2'6!%-W1S6i!%%0G6gQ!xa+j!sr'UO2Q4AQ6X!sx1k!%d2-4C!%6n-S6l!%d514!&m`,S6m!%7Y64!&k?,S6nO2!u93o!%7\44F!sZ/p!%5v36q!%7\56pO2S6!%cL-!sQ$s!%7_14FO2S6t!%7_-4G!%7_34H!tw5u!%7_14I!tg5v!%7_74IO2S6w!ti3xQ6g!~03yQ4@!x_-SO2S6z!tV1{!%#'H!$~yE!%+]?!%Wu$v!%,:P!%93$v!%#KNZQ2of0O2Q2Y!%#40!v9+p+03`O!%#9}!s+$Z!s+$[i2c!%4B%!%Kc$cQ6hQ!|vKjQ6kQ6lQ6oQ6qQ!z:+6tQ6uQ6vQ6xQ6yQ!x09!%=Kbr!%W?&!y^$|!%8LC!&SN$Y!%8A~!vx1!s+$cO4S6}Q6zg01ojS6~!#7pM6e!#=yNPQ14Q4jO1S7!&V\,S71O2S72Q1NQ72Q!#B]%7!#?f&!#BD6Q6F!vs%74!s4&!#@j%75!tU=}O1S76O2S77!t9$7Q!#B=%78!u2B!t|'S79O2S7:!se$:!#BU&7;!uqF4!#FQ/S7<O2S7=!so$=!u3+>!#?{$7?O3S7!s0$AO3S7BO3S7CO3S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3Q6Pg021HS7!t[%qQ11g021iS7KQ7K!+D>$3=S7LQ7Kf0Q6PO3S7M!#>{$g023TS7N!u7%f0O3S7OQ!s6+1O3O2!sM%41S7P!s=,Q!s3+!sZ$Q!#Y$$i2d1qpB012dO2i2e1p!s3$eS7RQ5sQ7Ig01k<S7SQ!tj'Q!tX'Q!tF-Q5sO3S7T!%4U$!t8'!s<&UQ!t<'!t7%Q6JQ5NQ!uU$Q6J!uV&V!s|'!sy'6JO3S7WQ!s|+U!t#,!sB%XO2O2S7Yg024hS7ZQ1B!sy$B!sF$!t/-OO3Q!sE,D!sE3N!sE00!sE3M!sE0H!sE3L!sE0I!sE3KO3g024NS7[!sJ'J!sJ3@O3Q5:!s4%O2!#I^/7\!#6BS!#?j$6mO2S7]!#?[+6n!#=@'6!%zN27^!#?/5G!#?/,7_!#=F37`!#?/57_!#>:/!sN$a!#?+2GO2S7b!#?+/H!tj,w!tj3c!#>z2J!tZ5d!#>z8J!t\5e!#9<:!%dd84JQ4KQ4LQ4WQ!%wV0S7f!%Eo2!s+%[f2Q!%w@B6!%?N%6O2S7gO4S7hf6Q!%vj$S7i!#?dC!%rhD!%pHB!%l<;~Q!%oa98O6S7jO7S7k!%mu_!%oK$!%Gh'S7l!%nl`v!%nl/S7m!%noB5c!toBa!s+$!%Hc&1x!%P6&5b!t3+n!%n7-!%HsF!s+$D!s+$E!s+$F!s+$G!s+$!z;:!%k[$5O2S7o!#Cs%!s3$!%\k$cf8O2S7q!{[$Nf5!%Io'4!%Io%S7rQ2Xf4!y|%!&t`%f5!%J%%6!%kW$7t!%J+%!sm$uQ7t!ug$Q7tO2S7u!}C1!s+8!%kUH!%kO'4N!&,D$7v!%kO74N!%KE%1BQ38p+031p!$j?&j!%kI/<S7w!w-$!#B\~!#B\,Q7YeO4O4Q!#=N$7RQ6BQ7HQ!#;cC6BO3S7x!#;c1!s<%y!#;c3B!#;c,B!#;c%z!s|'xQ!sn+yQ7y!xT%{Q!#9R+B!s~$!sf-O!#9R+BO2O3S7|!#9HS7]Q7^Q7`Q!#7r'7bQ7cQ7dQ!#6N<!{,'!#Mq2!%TV,}!~L[!#M<'S7}!%U-I5_O3S7~Q4nQ7~!%y3'!%SeM!|L%0!#N,$!%N\$f1O2S80Q80!#9^%!%SO,!{C+p,1P!#N?~!#N?-!s+$cQ7{!zg25uQ7G!zgE5uO3S81!#CL2!s<$2!#CL9!#C>'WQ!s`'82Q!#Bz%83Q!#@OU!z,X!#6@8!#=:,!#<D~!#<D+!#;bD!#;5D!#:`D!#;WF!#:c03h!%\H,Q!#:]~!#:]+7oQ7pQ7qQ7rQ!#9u07t!t_%2Q!#9XnQ!#8^~!#8^583!|u3yQ7F!|uFyO3S84!|u3!s<$5!|u4D!#8^,D!#8^$86!#MC3DO3S87Q!s|'85!#9_,!sB$8!}G%9Q!#M>/D!#8z+D!#M>%[!#M>,!sE1N!#9A+D!#Km$S8:!~<~!~<D!#Hk+!&At-SO2S8;!s:%g02W@!s-&!%fI$O!#LA%!sT'RO2S8<O3Q!&B?$Q!&B38!#I;72!#IK37hO4!#Ij4[!#Ie'4O2S8=O4f6!#J-4^O4!yd$!#bW_!~J$6]O2!&:;,4Q2OO1O2S8>!#bo3!#I5V_g01b\S8?!#<K+8>!&90i!&@K-OO2!szh!#ec$t!srK!&>Ja54!u,,7j!&;DD!#@OK!%m8%wO2S8@O3S8AQ4nQ5_!#@Z'!#KV~!#KV'6]f5O2!#ta$f!%m}$f6O2O3Q!#Ks$!'Bu&o!s0$!#un&f6O2f:!s7'f5!'|3$!#K}%5wO2!sj$!#K1n7vQ6[!#K#9Q6C!#vf'fCfD!#K'1O<!vL$!#9<~!#9</9!#Jt2eQ7E!#JtEeO3S8B!#Jt2!s<$C!#9<8!#9-'87Q!s`'8CQ!#8j&DQ!#7u~!#7uD1!#7x3!#7m&Q8<!#7FN!s+-7gf7!#Z+,!s2/!#7e&8=f7!#6}%!#7`+!#7>%3!#8G77Q4]!ss1!#7`Ga!#3``1rO2S8E!#5jg!s}$!#oO+!sr+!tZK2?O2S8F!#4&&8O8!t^ah!wO$AQ8FO3Q8?!#5,+!#9Ek18!#9En!wMM!#9Ea3e!u,,!&PF0!#J8\!vz+!sSAo!tT$o!#9VvH!#9\>1HQ2aQ4AQ2i!#8M-!$0p+!&$j$wO2f7O2f2O3Q5>!#9k%7!#9k-7O2f;!#9k,6O2Q2Xf7f7!#9cmH!#9i/S!#9i>z!#9l+4fX!#9l2!vn%!#9l~!#9l/D!#9l20Q7D!#9lE0O3S8G!#9l2!s<$H!#9l30!#L&,!#tw$!#9w&GQ!sk'8HQ8H!#9w$I!#Kc00!#KD+0!#q{5!sE1N!#L&/0!sE3M!#L&+0!#pq&!#^F~!#^F1!$,6=}!#6,Z!#DB+{O2O3S8JQ4nQ8J!~<I!si2~!si%K!si$K!~R+!$,ZD!||&Nf0!tV$S8LQ8L!#^a+!t$$S8MQ8M!#^b+f0Q1fO!&P\$!{W~!{W1I!{W273Q7C!{WE73O3S8N!{W2!s<%O!{W4H!{W-H!#T[%P!#T[3HO3S8QQ!s|'8O!|X-!sB$R!{v%S!{v1H!{8,H!{v6!sE1!#zs3!sE1M!|=0H!sE3L!|=,H!#z0+S8T!|B~!|B~!|B56E!{W%UQ!&b=471!sB%V!|XN8V!t#'2!&DD'!t@2G!s|%W!|kY6EO2S8!s3&71O2S8Y!|u'Q8Y!tF$!sP&GO2S8Z!|}1_!|}~!|}8S!|}$S8[!#9Y,4Q7B!#9YE4O3S8\!#9Y2!s<$]!}$4I!}$-I!}$&^!}$4IO3S8_Q!s|'8]!t#-!sB$`!}$%a!}$1I!{{,I!}$6!sE1!}$4!sE1!$+u3!sE1L!}G0I!sE3K!}G,I!$+Q-S8b!}I~!}I~!#Ee'!|5'g02ZF!wW$|Q4q!uR%c!|:&S8d!};HcQ6|!}3824O2S8eO3S8f!}6Sf0!|f%1{O2S8gO2S8h!}-'gQ1Y!}-'!t2%i!}-1iO1S8j!s~$!}1~!}11a!}1&k!#;3,5Q7A!#;3E5O3S8l!#;32!s<$m!#;38!#:}'8QQ!s`'8mQ!#:a&nQ!#9&~!#9&~1HQ!#8l-8U!yr$S8o!#8dNU!#8K&7O2S8p!zZ%!#8QU8!z,%X!$AC$8q!#8H+X!t&$Q!#8>~!#8>Gn!z3&r!z3-8Q7@!z3F8O3S8s!z33!s<$t!z3F!s`&8t!z3+u!z3~!z3~!z35!#?y+6!#>{$v!z;O!#?`':!#?y&!z8[f0!tP$S8w!z7,w!s~$!z7~!z7Ju!z7&x!z7-;Q7?!z7F;O3S8y!z73!s<$z!z7F!s`&8z!z7+{!z7~!z7~!z7?9!z7%|!z7O|Q8@!z/e9O2S8}!z/,}Q5w!z/~!z/L!$0'$S8~!z/->Q6!#5@F>O3S90!z/3!s<$1!z/E!s`'91!z/'92!z/~!z/~!z/?<!z/$93!z/N93Q!#<Jbf0!tH$S94!z/+94!#<I~!#<IL92!z/%95g025B!z1%O2S96O!s$;3Q6fei2f1H!sj$fi2g3Hh!'1c$gi2h3Hh!'1~$hf1f0O2n200100001012!s/$0!$M1$fi2i3Hh!'2a$i!sS+1!sS;j3Hh!$|x$j!sSEk3Hh!$~M$k!sSEl3Hh!|%%l!sS'1!sS<m3Hh!%5Q$m!sS?212fQ!&o>$iO6Q5p!$}X$O2e!$~z$6Q5oQ5m!$}k$3^fGQ6QQ!$os8!$y13!$tH%97!sH4uQ1VQ2T!$}#&9!$]'365Q66O!$^L5!$~-$XQ1RO1S99O2!s:/9O1S9:O2S9;O4S9<!$_<2!$z%'!$y['!$y='6?!s/'3Q!$xx2!s$%!$q_$9=!$q_4!s:%!$q_0!s:%!$q_0!s:%!$q_0!s:%!$q_0!s:%!$qj$}Q6zQ!$c,'!vi+!vP6FQ7!|1$>!sI'!uu4!$ag'!$a;'!$`]'7!s\'7!uu%S9?O3S9!s0$AO3S9BO3S9CO3S9DO3S9EO3S9FO3S9G!v8$!#8V+97Q9!$A^E97O3S9H!#8V1!s<%I!#X08!#Wz'8_Q!s`'9IQ!#W^%9JQ!#U^~!#U^d!#TnK8e!#7n%!#TUQ!#TA-24O2Q!#T7-Q!#T0~!#T059J!#h:198Q9!$=oE98O3S9K!y-3!s<$L!$GfD!s`'9L!$Gf&9M!$Gf~!$Gf~!$Gf~!$Gf~!$Gf:2T!$Gf~!$GfU!t_$!$Gf~!$Gf~!$Gf$9M!|u3>Q9!$5PE9>O3S9!#r12!s<%O!#HUE!s`&9O!#HU'P!#HU~!#HU~!#HU+8U!#H?G8o!#H4\8X!#S7%q!#Gz~!#GzHP!yQ3<Q9!$%5E9<O3S9Q!yQ3!s<$R!$_q9!$_c,!s`'9R!$_c&9SQ!$_7~!$_7Q!$5z[!$6n5!#m#c!#68%99!#68-!#?+E!s`,!#^6'!$`@,!'5%R3Bf1!$2b'1!$3B$!ta$!#P5%f1!t6$!$FH$2!xn'!#672!$`^1p+031!'52~!s+$!{Y2S!$1h24Q9CQ!#m<19BQ!#fA19AQ!#_B19@Q!#XK19?Q95!$&9/6@Q8[Q!#QY93Q9=e!te$f!w5$g!s+$!#QBC!s+$!#Q;C!s+$j!sLHk!sLH!#P~C!s+$!#PwD5p!#PZ$O2ef1O6O6g027:!%YK$!%Or'p!%YW%6f7f0!%'Q$8VS9TfGp,!+7#%!%9k'IO5!sH$145S9UQ1lfGQ9;Q4Jg015MS9Vg02==S9Wg03@5S9X!%E%%!{~$1S9Yg02>TS9ZQ1>Q1LQ1=!'mu$9[Q9YO3!$GN$9VO1O3S9\!+yq$!t6'!%DV'4JQ9VQ9WQ!'u;9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%EU!%@,+!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S9]Q!#DS/!-kV'4Q!-hS$!s$$2S9^Q9]!#Dg2_!#Dg1z!#Da+9XQ6VO1S9`!t-&9^Q9`!sg3a!sg2|!sg%g016dS9!//~'NQ1vQ1;p+04VO2S9c!%^=-!#F#+!sV7RO!,2/$!sN$!tH+O3!tG$g02?3S9dfGQ1iQ5\!s`$!,DY,S9e!sN'@PS9ffGO1!s5%AkS9gfGO1g02CGS9h!u7%1ig03@UQ1<g02GDS9iQ1<Q1j!uz$<!tm'IO2S9jQ9XQ2tO1S9kO3S9lO3S9mQ9XQ1IO1Q25O4S9nO4!#Q,$!s$'g00=dS9of!$y[$9TfI!#J[:!vt&JQ9;Q!#IY0J!#IY+!x11JQ5zQ!w[1J!w[+!v~9YO2S9p!wVMU!wV?Q9dfJ!wQ&!wA&Q9ffJ!w<$Q9g!s0$!w2%!sM$!v>5!u/,K!un5K!un;K!un5K!unBZO2S9q!unD9c!udAK!ud5K!ud+K!ud+K!ud7Q9ofLO1f0!u%&M!uh5N!uh;N!uh5N!uhB]O2S9r!uhEp!uhAN!uh5N!uh+N!uh+N!uh8!t{+O!uO;O!uO5O!uOB^O2S9s!uOEq!uOAO!uO5O!uO+O!uO+O!uO5Q9ofP!x7-Q!uS;R!uS5R!uSBaO2S9t!uSEr!uSAR!uS5R!uS+R!uS+R!uS6!ty+S!u45S!u4BbO2S9u!u4Es!u4AS!u45S!u4+S!u4+S!u43Q9ofT!w_-U!u85V!u8BeO2!u5Et!u5AV!u55V!u5+V!u5+V!u54!tt+W!ttBf!ttGu!ttAW!tt5W!tt+W!tt+W!tt1Q9ofX!w%-Y!txBh!txF!sS+d!#9cBZ!u&5Z!u&+Z!u&+Z!u&2!sc%[!sc5[!sc+[!sc+[!sc/Q9of\!ue%df]!sg5^!sg+^!sg+^!sg0!sN%_!sN+_!sN+_!sN,Q9of`!t5%ffa!sR+b!sR+b!sR-!sB%c!sB+c!sB'Q9ofd!sl%gfe!sF+f!sF+!&62$26Q1HQ9Tfhp,1P!%s#,Q1IO!$8m$YfM!#jC++03IO6Q9Tfg!#@J$!$um2!#@P$!t'0!y2$i!#d1$!x]$WQ9X!+#3$!#cy&v!#E?&[Q9v!#E?0!&7h'J!tT0JO6!t$&h!t$5!te,!t/'w!t/-w!t/3Q2dQ1CQ1D!z$%!s-%!s6'@Q9Tfj!uc:5OQ5PQ1Df0!t5%x!#CD$!&9O$!s[%3?!#3y-j!#8m5dfjQ1iQ2t!}`$x!|1-!yp'j!xt+!s0$!tl%<O1S9yQ9y!sA$!xL$kQ1if0!s]%!$|E$!to&<!to%Q2tO3S9zQ1BQ9yg02D\S9{!#Fp$E;S9|!uD&1O2Q4!+\\&f0O3g02ERS9}Q1DQ1<!s+$L!/59$Enf0O1O2i2n1!-+u$nS9~Q9i!sn$Q4JQ1Dg02Gap,1P!vT$2Q!/W++:0O3O4O3O2O2i2o2w!si%o!#5\&!s$%i2p1l!s?$pQ5NQ9Tfi!wV=!u'$!wL-i!wL+S:1!wO,i!wO1S:!~x'i!wR,!st&!wW/S:3!wZ&i!wZ+!s0$1Q!wR2j!wR&S:!x4%!w;&Q!w6$Q9|Q4P!w&,S:!'#9$!w$+9~Q:!sc$6!v;%!v5%S:7O2S:8O2S:9O2S::O2S:;O2S:<O2f1Q5NQ:1Q:<g03AgfiQ1If1!y#$5NQ:2Q:;fG!s1$3Q::f;!vk$!u@%:9f7!s5$!uE%:8f3Q7SQ9yQ:7Q9n!sA$!uM$i!#3G'!yz4Q9nO2S:=!y~':>!ui0:5Q9nO3Q:6O3S:?O2f2!tZ$>Q:?Q2dQ5M!sm'mO2Q5M!t++f0!sx&i2q1n!v$$qS:@Q2d!t'$l!s+$!+IS$p!so&9kQ:@!+4h&tO2!t$'lO2g03CL!s3$jQ9kO3O6Q9mg03Cn!sH'O6Q:=g03D!sM%!#O>0O6Q5:!v6$6O2!%8/$!s$/!#36%i!#36A!{i+2S:AO1S:B!zq%!z`%!zJ7:B!~v6!zB=!z3;:A!~71!z00!}k$!#5X'!}R/!}L7eQ!/b;'p+04lO6Q9ofiO1ei2r2ZBpB212ri2s2HD!s2$si2t3WS!$I7$ti2u3SJ!s3%u!#x?10!$Iq4v4PAD!sT%v!sTEw3SC!sS%w!sSEx3_H!s3%x!#x{1!sS6y2_!%4T$y!sREz2S!sR%z!sRC!s+$r!sLHs!uG=OFi2{3ST!$1&${i2|3MU!s3%|i2}2K!v1%}!s+${!#}mBi2~3MI!sY%~!#}$Bi303WM!sS$30!#}UG|!#}UBfpf0O!$R,$f!w2D312m!tL%1!sR%i321x!vC1132!sW-33t6a!sX$3!vp7!sS143t5!sS%4!sSE53t4!sS%5!sSE63t3!sS%6!sSE73a7!sS%7!sSE83a!uW&8!sSE93a!uW&9!sSE:3a!uW&:!sSE;3a!uW&;!sSE<3a2!sS%<!sSE=3a1!sS%=!sSE>3t!t$&>!sSE?3t!t$&?!sSE@3t0!sS%@!sSC!s+$bO!-n#/Q5G!,,n%ei3A2MUpB213Ai3B2RS!s2$Bi3C2O9!t1$Ci3D2O8!s2$D!t=2!}K6E2O7!sR$E!sREF2!||%3F!sREG2!#J;$3G!sREH2!#I9$3H!sREI2!&[O$3I!sREJ!#:6%3J!sREK2O!~|%K!sR?2!sR$L3Q2!sS%Li3M3Q2!sl$3M!s`+!#6-:3N3Q1!wm%N!taEO3Q1!x6%O!sSEP3Q1!x7%P!sSEQ3Q1!x8%Q!sSER3Q1!x9%R!sSES3Q1!x:%S!sSET3Q1!x;%T!sSEU3Q1!x<%U!sSEV3Q1!wh%V!sSEW3Q1!x0%W!sSEX2Q!x/%X!sREY2Q!x-%Y!sREZ2Q!x,%Z!sRE[2Q!x+%[!sRE\2Q!x'%\!sRE]2Q!x&%]!sRE^2Q!x%%^!sRE_2Q!x$%_!sRE`2Q!x#%`!sR?!}>%a3MID!sS$ai3b2Hx!s2$b!t3Ec3Hkk!sS$c!sSEd2MM!sR$d!sREe2ST!sR$e!sR'!$hy;3f2MF!sR$f!sREg2MI!sR$g!tREh2W!t~%h!sRC!sL$A!tLCft!#BDNi2mB!s~$!$C52!#;^5j2!wL&j!sRC!s+$5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH!#A1Ek2H!vz%k!sR7!s/%!sR'l3Hs!s3$3l!sSEm2B!zu%m!sRC!s+$0!uGH1!sLH2!sLH=o").
Qed.

End SB.
