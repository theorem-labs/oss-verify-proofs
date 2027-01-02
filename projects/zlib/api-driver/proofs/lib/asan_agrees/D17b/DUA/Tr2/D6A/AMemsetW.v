(* reloc14 0923fc9fb2622874117c0d9995c2b23f *)
(* mmap-port (A-RT, ASan line,           ): the walk of __asan_memset ([a1115], the instrumented code's memset) on
   the set-16 dsl ASan image, in the u2h-s16 kit's evt form, after          's AsanW/I_memset (the interceptor at
   [a1115] runs the same checks; this frame is 2128 bytes, not 2144, and saves ra / s0 - s5, not s6). The flag
   replace_intrin_cached is 1. Then, for n = 0, REAL(memset); for n > 64, __asan_region_is_poisoned (F_rip) and
   REAL(memset); for 1 <= n <= 64, the aligned shadow-word check, on a nonzero word the byte check, and REAL(memset).
   REAL(memset) is musl's memset (F_memset). The cells read once (the flag and its .got slot, REAL(memset)) are
   read-only facts here; D6A/AsanMemset6a bridges this to Callee6a r3's asan_memset_run6a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_memset. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_rip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_AMemsetW () := KReplay.lz_vm "#$tPI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C>9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A8AMemsetW7CANSEC1!so&3INV!tP25Logic3and00C9!tIT3Lib4Step8rw_cellsC<!u6a5AsanW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3addC!xI@;bv_unsigned!xP>Z03!x'G1K!x';4list02I!v^Y5Cells4cell00K!sje!tvC1!xVZ5Frame3stk!sg`5munch!{o<4prod00I!wu?0K!sdA!uXa5wmono!siZ3Mem7mem_inv!z1@2!zyA7Z_to_b!sjA1!}hao!}h&!skU4LibA6Shadow:unpoisoned!vR^5wr_at!tYWSpec9AsanEmbed4shad!#39<sub!ue[5ExecF4evtFC=!#7Ju<am!s7$_post!vhZ6MState2MS!~BamkRK!#:HB2!t1Z8PropExec7seg_rom!#;8~5BL_ok!t0~s2BL!yha8rng_sub'I4!zt&9micromega:ZM!s1';!{1%!t,$!#5u-!#8170K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE!#>F=!v=$!uuG5!t5E3!wk<8B!sm&!sH6!{@-CZ!sT$Checker_soundK!#E|62eq01!xb=bool!#>Y>!sF$1I!t$;0!ttA=!tt0C!{l<4fin!#9w<2le!#34`3rngC!u978eq_ind_r!#7=b6v_xori!#@,@9bv_!#G~&!#MsB1!sqAD!#@x%_obligation_1!v_<4lxor!#AqAbv_wrapC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop06!szA7Prelude4sext!wNc8alu!wP%!yG[StepF<sf_evtF_step!uaHinstr08K!uaItree02!sSO1!#?AC1!w,;?!s<2>!t,$!sE+:fetch_word!~eB2!t0Z8is_ecallI!vhM0!yKBDecodeC:d!s-$_any!yQ[!x_$ast8sf_congTK!u\Y>machine_result01I!snY=!sn'state!#7B3!#4g$4Tru!y'$!}<L1!|ihaddi!#6H;trans!#Mt^D!#Vv&_!#55&add!t=87f_equal!sC86eq_sym!#5e;9add_assoc!~9N5!sRG;branch_cond05!#5NH6bv_ltu!z}k!#9/A6!vs&!t<b<sf_!ub&pc!wK<!#=k>3ltb!tTZ7ZBridgeBinr64!#]C'_lit!sxb6zr_litK!#@c?!#Js/!#EsD5Psatz06!sOK2!#7+;3nat!sEC1!u2N!#FJF!#G|E7!#HnH5!xy=pow!#D'=t!sB<6shiftr!sF=ltb_lt!z^89False_!#M#4!sE%5!sE$00!t&Age!#Dge!#6R$!#BUB2w0!#X-`6w0!{B%!#4uQ6C!#>T;negb!v?=modulo!u'aA!~;/!#Ew%!wt7proj1!#J~'4Bool!s'$=negb_true_iff!urT2!#7iLeq!v%=3eqb!u-83no!{D=7eqb_neq!v`a=!#<9&plus!yYb;lit_add!y^K!#<%%3!#9db:sf!#?C$MR!sqc7sf_btgt!#MuA!#oj,_in_range!sYA:bv_!{X$us!#KB`=stk_lo_nonneg!wwa<!#;b/!#7M4;ZifyClasses7rew_iff!#PT<of_N!skB9and_morph!sOB6eq!t;$!sLA5mkre!#Ck88iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#q==N!#y#W!#d#-evtF_cut!#y%h5F_rip8rip!#j`$!s{sspec!ug[!#p9%5KHIGH!#h\~6BND!#ig~ofs3BND!u~b4KE!sjX!~m$ExElim:ex_elim_15!#?2aret_pc!#FQJ!#eN>3Pol!#E`7!#Dq5!#F/F6!#c28or!$'1[3Tac5dfact!sg^>call_ctx_introI!sp]4ibnd!$%&[!sh,1!#VW73and!#fn9!#Vr$!#G8<7add_0!#dz[3Tac6ibs_ok!sh^8!w-'!sjZ!#wr$?wr_at!#?Z$por!xg_F!$1Z&!st,!#Q_]!tm%B!sz5!|$F!#gF<6of_na!tba=disjoint_from!sq[Cells:!uR%size!w?`o!w?tFstk!su-!ui'!sz`;munch!#^{_!so%<!so%weaken!#@759SatDivModCZ_mod!#E8%!#E?&!y3;>pow_pos!sNC:pow!sJC7div_mo!#[\=mul!sC=div!sC<=mod!tu$bou!#\e=!sM$neg!sM25!#Cu$PreOmega1Z;div_0_r_ext!sL>mod!sL+!x&Y9LiaTuning9zify_done!~'F7!yA`7outside!sk`6sub_fp!{cawmono!{c`!#QR&!#?y$_even!#U>S!#5q=eqb_eq!$/3~2LX!#F\~6inv_of!yjF2!#Y75>negb_f!#^j$ff!#b<M3!#DLJ5!sOK7!#bjD!#FVZ!$5v+v_auipc!y#=shiftl!t6Z4StepF!#oM6_r!#~{Dconca!#{jc7b!uY%!#Z`M!#hC,5Lists7ListDef6Forall02I!#hd?!#RSa6acc_in!sk\!#YN$rng_acc_litZ'!uGC!#G%,!sG90!v]N6!sRHmsize04!xM[!#]x&?sf_install_load!#]MDextract!$Ft=N!$#DL6BvBase@le_bytes_to_wordI!#iXC4core!vvC!sO,1!#erH9bvmap_set!vwgload8_direc!svd=sf_addr_ztobv!~4c9b_add!$/j^!#dQ-refl!|}aAeff_fp!vP$!#RR$!xGE3eff!$$7W!tF-;sf!~D$con!vrd5!#{r_!#6n'!$%o%!#37M:!x2c6!yr$4!u1c6v_srli!$,=M7!$7SIz!$7Sj!tnL!vx%9!v1fandi!#jD<land!vON:!u|h!ta$!|FZ!#b>%=s!s,$_probe8!#g0h7RtCells=no_image_asan!$D<9x!$7[<!$5IBov_read!#9h$!voZ3Mem2wa!vdW!$X\06ASHOFF!tU^3le8!se^8load_u6!#?1c<!#;8%_goal!yub8shad_!#Tp>?!$'T$_div_pow!$X9c4v_o!$+J<3lor!}]N!#3>dalu_o!#dKZ!$3g/!sld7zr_word!#oX~3LW!$^NV6Common6StrFun?land_align_down!unb<zb_lxor_ones".
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section CANSEC1. Context {rc : runConstT}.
(* the run returns to ra with every callee-saved register, sp and a0 kept; memory changes only in the stack window
   below sp and in [dst, dst + n), which ends filled with c's low byte *)
Definition amemset_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2224, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (bv_unsigned a0)
         [CB (Z.to_nat (bv_unsigned a2)) (repeat (Z_to_bv 8 (bv_unsigned a1 mod 256)) (Z.to_nat (bv_unsigned a2)))].

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (junk : list byte) (RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2224)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis LAY : rt_layout m.
  (* replace_intrin_cached's .got slot and the flag (1), and REAL(memset) *)
  Hypothesis FG1 : ro_cells asegs m AddrA.a___asan_memset_1 [C8 (Z_to_bv 64 AddrA.d__ZN6__asan21replace_intrin_cachedE)].
  Hypothesis FG2 : ro_cells asegs m AddrA.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)].
  Hypothesis REAL : ro_cells asegs m AddrA.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrA.f_memset)].
  Hypothesis DST : rw_cells asegs m D [CB (Z.to_nat n) junk].
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis APPD : app_blk D (D + n).
  Hypothesis UDST : unpoisoned m D (D + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis R2 : (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR2 : wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RD : rng RNG D n.
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).

  Notation POST := (amemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 lo m).

  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells asegs mc (bv_unsigned sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk asegs mc lo (bv_unsigned sp + -2128)
    /\ stk asegs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56)
    /\ munch [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m mc
    /\ wmono asegs m mc /\ mem_inv asegs mc
    /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc /\ ro_cells asegs mc AddrA.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrA.f_memset)]
    /\ unpoisoned mc D (D + n)
    /\ wr_at asegs mc (shad RLO2) (shad RHI2 - shad RLO2).

  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ KHIGH <= lo /\ 0 <= n < 2^64 /\ n <= 2^40
     /\ 0 <= D /\ D + n + 8 <= KEND
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0)%Z.

  Lemma BND_ok : BND.
  Proof.
    unfold BND. pose proof (bv_unsigned_in_range 64 a2) as Rn. unfold bv_modulus in Rn.
    destruct ST as (L0 & _). destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R2 as R2'. unfold sf_hide in R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rn.
    first [clear -Rn L0 LO KLO NSZ LED AD R2'; Z.div_mod_to_equations; nia | Z.div_mod_to_equations; nia].
  Qed.

  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ 17594333495296 <= lo /\ 0 <= n < 2^64 /\ 0 <= D /\ D + n + 8 <= 2^47
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B. unfold BL. lia. Qed.

  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1 & REAL1 & UD1 & WR21).

  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2224) 2224) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in DST; change (?P) with (sf_hide P) in SEPD; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.

  Lemma inv_of : forall mc,
    rw_cells asegs mc (bv_unsigned sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk asegs mc lo (bv_unsigned sp + -2128) ->
    stk asegs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56) ->
    munch [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    rt_got mc -> rt_shbase mc -> rt_layout mc -> ro_cells asegs mc AddrA.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrA.f_memset)] ->
    INV mc.
  Proof.
    intros mc FR ST1 STP MU1 WM1 MI1 G1 G3 G5 G6. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B.
    split; [exact FR|]. repeat (split; [assumption|]).
    assert (SS : forall lo' hi', (0 <= lo' -> hi' + 8 <= 2^47 -> shad (hi' - 1) + 1 <= 17594333495296)%Z).
    { intros lo' hi' H1 H2. rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
    split. { eapply unpoisoned_munch; [exact UDST | exact MU1 |]. cbn [disjoint_from]. pose proof (SS D (D + n)%Z). lia. }
    eapply wr_at_transport; eassumption.
  Qed.

  (* [a1115]: REAL(memset), then the epilogue *)
  Lemma LX : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f___asan_memset + 0x90)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep IV.
    assert (DST1 : rw_cells asegs mc D [CB (Z.to_nat n) junk]).
    { unfold sf_hide in *. eapply rw_cells_transport; [exact DST | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
    zstep. zstep. zstep.
    unfold sf_hide in SEPD.
    apply (munch_weaken _ [(bv_unsigned sp + -2224, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z) in MU1.
    2:{ unfold sub_fp; cbn [outside]; intros; lia. }
    clear GOT1 SHB1 LAY1 REAL1 WR21.
    call memset_spec; [exact DST1 | exact MI1 |].
    do 10 zstep.
    pose proof (stk_merge asegs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). finish.
  Qed.

  (* [a1115]: the byte check's loop over the shadow bytes before the last *)
  Lemma LWL : forall mc (k : nat) (c : Z) x5 x6 x7 x9 x16 x17 x18 x19 x21 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (D + n - 1) - c) = k -> (shad D <= c < shad (D + n - 1))%Z ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3)) (Z_to_bv 64 0) x16 x17
               x18 x19 (Z_to_bv 64 (bv_unsigned sp + -2128)) x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f___asan_memset + 0x1bc)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1 Hk Hc. prep IV.
    revert c x16 Hk Hc. induction k as [|k IH]; intros c x16 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (D + n - 1) = 2147450880 + Z.shiftr (D + n + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd asegs mc D (D + n) c UD1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K; zify_cond K.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LX; eassumption.
  Qed.

  (* [a1115]: the byte check (some aligned shadow word was nonzero; shz makes every byte of the range's shadow 0 or
     an addressable partial last granule) *)
  Lemma LWS : forall mc x5 x6 x7 x9 x16 x17 x18 x19 x21 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 (2147450880 + Z.shiftr D 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3))
               (Z_to_bv 64 (D + n + -1)) x16 x17
               x18 x19 (Z_to_bv 64 (bv_unsigned sp + -2128)) x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f___asan_memset + 0x1a0)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd asegs mc D (D + n) (D + n + -1) 1 UD1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((D + n + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LX; eassumption.
    - eapply LWL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  (* [a1115]: after the flag test; the size checks, then region_is_poisoned (n > 64), REAL(memset) at once (n = 0), or
     the shadow-word check (1 <= n <= 64) *)
  Lemma LB : forall mc x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f___asan_memset + 0x38)) fc None mc (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_AMemsetW ()) [] "#446p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4p'5g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=Q1:!s%Sg002]S1>fAO1f0Q1>fBO1g004=S1?g004XS1@g005]S1AfCg006nS1Bg007KS1CQ19p,2spO2S1Dg0085S1E!uV/8SS1FQ1FQ!u\'GO1S1H!s2%IO1S1JO2S1Kg0098S1Lg009XS1Mg00:\S1Np,2s5O1Q1LQ1MQ!s6%4!s623!s622!s621!s620!s61ra!uh$;`S1OQ1MO1O3!s$/S1PO4Q!v'$<@S1QQ1AfCp,2loQ1BQ1DQ!ug-!s%$F!s+'6!u\%RO1!s$,S1SO2S1T!sy$Q!st&Q1TQ1K!t4'=AS1UQ!v%$>DS1Vg00>dS1WQ1WO2S1Xg00?BS1YQ!s9$!tS=!tV+!yj$Z!tL%[O1S1\!t\,]O1S1^O2S1_Q1DO4Q1OQ1XO1S1`O3S1ap,1mfCO3!ti%?bS1bQ1A!s<1@eS1c!u?$O2!uL$@Q!yB&AhS1d!{[2!tj1!s8/F!sA-2!yJ/eO1S1fO1S1gO1S1h!u3'i!vx1j!s51k!xS+g00BFS1lQ19Q!t^0F!s+7!tX2F!u&1!ta&mO1S1nO1S1oO1S1p!tI/!s$8!zS/Q!tY9!tD2F!s>:!v+$qO1S1rO1S1sO1S1tO1S1u!tMv!vF2!tE$vO!uy$w!t=>1S1xO2S1yO1S1z!tHC!t?5!sA+!t34S1{O1S1|!s:-!uRC!sp%!s]$}!s]Q!t4-S1~!sX%!#3&4S20!~,&!{_%Q1x!t#C!s%DF!s%IGO1S21O1S22!tw+23!s/'4!s:,5!uo-!s$8S26O2S27O1S28!u\,S29!uR2~!uR7F!s%~!u2E!s$AS2:!x\8g00BlS2;O2S2<O1S2=!sG&2=!xT1S2>!#7B&CJS2?!v#&d!w~F!{F+2Q1r!twE@!|8LF!s51!sJ+g!t3C!{'1S2A!uQ'DOS2BfCQ!#=k&a0O2S2CQ1BQ2!s<-2O2S2DO2S2EO3g00EYS2F!#8>&FZS2Gp,4RLO2O1g00GaS2HQ!s:%HI2O1Q!sF-O2S2IO4O2!s$5g00H>S2JQ1Ap,3RNGg00IAp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!ug$p,2a1!u[$p,2lop,1mOGS2Kg00JcS2Lg00KdS2M!tV$!wh'TO2S2N!t_,fCfBfA!tt$f@!s}2f?f>f=f<f;f:f9f8f7!toCf6f5f4f3OOp,1F!tB'B!#576F!y>7!s8%oO1S2O!yz%PO1S2Q!s2%RO1S2S!y93!t'$IO1S2TO!x]$U!vA$g00LeS2VQ1:O1S2WfDg00MGS2XQ1AO1O7O4f1!#3-%EQ1KQ!#Ao%!#@t%F!#Aj%!#A1/F!#A1,Q1UQ!#?W%FO3!s7$!#?R'!s7'c!s[$!#?M-FQ1kQ!#7#0FQ1xQ29O4S2Y!s<0~Q!~$&Q!}{%FQ2@Q!{h&Q2BfFQ2CQ2EO3Q!{9%F!zl/Q!zj;!uD,G!uY7G!uY9G!uY3G!uY/G!uY/G!uY'S2Z!s<0!u\%!s90!uY3G!uY2G!uY2G!uYFQ!}>-Q2KQ2LQ!{j'!{_0GfFfE!{_%D!{_3!{{$f@!{g,!{_D!|/&!{_&!zB&Q2WfHQ!z0/0!w,&I!wB7J!wB'S2[!wE1J!wE3J!wE/J!wE/J!yx5J!wB5J!wB5J!wB2J!wB2J!wBG!uB+K!y^9KO3S2\!uB1K!uB/K!uB/K!uB5K!uB5K!uB5K!uB2K!uB2K!uBD!y\KKfJ!x;$spfH!y\3!yx$fD!yd,!y\D!z+&!y\5L!y\8M!w'9N!yD3N!w$/N!w$/N!w$5N!w$5N!w$5N!w$2N!w$2N!w$E!u&0O!u&3O!u&/O!u&/O!u&5O!u&5O!u&5O!u&2O!u&2O!u&B!y&KOfNfM!y&%L!y&3!yF$fH!y2,!y&D!yR&!y&5P!y&3!vk+Q!vk3R!vk/R!vk/R!vk5R!vk5R!vk5R!vk2R!vk2R!vkC!to0S!to/S!to/S!to5S!to5S!to5S!to2S!to2S!to@!xZKSfRfQ!xZ%P!xZ3!xv$fL!xb,!xZD!y&&!xZ5T!xZ3!vX+U!vX/V!vX/V!vX5V!vX5V!vX5V!vX2V!vX2V!vXA!t\+W!t\/W!t\5W!t\5W!t\5W!t\2W!t\2W!t\>!x4KWfVfU!x4%T!x43!xP$fP!x<,!x4D!x\&!x45X!x43!vE$Y!vE/Z!vE5Z!vE5Z!vE5Z!vE2Z!vE2Z!vE?!t#+[!tM5[!tM5[!tM5[!tM2[!tM2[!tM<!wjK[fZfY!wj%X!wj3!x-$fT!wr,!wjD!x:&!wj5\!wj3!uh$]!v65^!v65^!v65^!v62^!v62^!v6=!s}+_!t85_!t85_!t82_!t82_!t8:!wFK_f^f]!wF%\!wF3!wb$fX!wN,!wFD!wn&!wF5`!wF8a!uy5b!uy5b!uy2b!uy2b!uy;!s{+c!s{5c!s{2c!s{2c!s{8!vtKcfbf!#U{$f`!vt3!w8$f\!v|,!vtD!wD&!vt5d!vt8e!ud5f!ud2f!ud2f!ud9!sf+g!sf2g!sf2g!sf6!vJKgfffe!vJ%d!vJ3!vf$f`!vR,!vJD!vr&!vJ5h!vJ2!uO%i!uO2j!uO2j!uO7!sQ%k!sQ2k!sQ4!uxKkfjfi!ux%h!ux3!v<$fd!v$,!uxD!vH&!ux5l!ux3Bfm!u:2n!u:4g00NOg00P1g00QPS2]!uF%!#RH$2HQ1D!s1$O2S2^Q1_Q1dQ1]O1S2_p,4RSTK!#s%&Og00RWS2`O1g00SCS2aQ!s3'cS2bQ1Wg00TAS2cQ1Wf2O2S2df1g00T_S2eQ1WO1O4S2fg00U=S2g!s8$g00U[S2hg00V?S2i!s;'VjS2jg00WIS2kQ2kg00WiS2lg00XIS2mQ!sQ&Q2jQ!sG$Q!sB%mS2n!tX%YXS2o!u0$3O2S2pg00Z;S2qg00ZbS2rQ1WQ!sG&!#qI%2S2sg00[ES2t!sD$_O2S2uO3!ve$[hS2vO7S2wQ2VQ2k!tu$\HS2x!tZ7Q!tq9Q!tl$Q2pQ!tW$\lS2y!s7$sQ!tB%1^O2S2zO3S2{O4Q2vO7!sqB!sf%{Q2uO3Q2q!s7'pQ!uY&sQ2p!#hP$|!sw&O7O8g00]O!s},lO2S2}g00^1f0f2g00^cS2~g00_=S30g00_]S31O2S32g00`=S33Q!s>$`Wf0f2O2Q31O3dg00aC!tE$;f1O3O4S34i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!zJ%g00abS35f0Q2Hf1!wn$O2S36Q1?Q35f1Q1Bf2!vi%37O2Q35Q1BQ37!sP$Q1Bf1Q2Hf2f1!#=l&!$%4$pB1123!s+$4f0!|$'p,2LOO3i257__arith!tv$5O7g00b>S38!#3$%1_Q2_O3g00c@S39!$%O$c^!~p$g00deS3:Q11Q1fO1S3;g00eMS3<Q3;Q1dQ24O1S3=g00f0S3>Q3;Q3=O2O3S3?O2S3@O2S3AQ1:Q33Q1:f0!#n?'fcS3!#j~$!#pSW2:O!#lQ5S3C!s1,D!s1,EO2S3FO2S3GO3i261b!w`$6Q2~!tj$GO2!to%!#h5%!th$g00gAS3H!s7$@!#=t%3GO3e!sR&3A!s5%g00ggS3Ig00hOS3J!vZ'i;S3K!vG$9Q3?O3S3LO3S3Mg00if!sK$!vN$?O3O6!sy'MQ3GQ1:e!wX$joS3N!#7s0!#7p6qfpfo!#7p$n!#7p2mfl!#88$fh!#;:+!#7p?!#8D%!#7p4r!#7p&Q3<!y$$7O1S3O!x/-!#kK-!#z~:F!s+3!#wR$S3P!ws'Q!xD5R!s95SQ3>Q3OQ3S!z,%Tg00l:S3UQ3J!to'mO1S3V!to$qO1S3W!sZ$!s7$!sy$2O3Q3<!s8&12!sW&XO1S3Y!sQ-Q!sQ'?O4S3Z!sS$!{^$[Q2Lg00lfS3\!x+$!s+?g00mS!#mX$3]g00n@S3^Q1:faO2S3_Q3]O4Q!s8%kO2S3`!s8/oO2S3a!su']!s<%!x4$O2!sN$S3b!sS'!y0$O2S3c!tS1!s\&fg!sY+d!sW+a1O2S3e!t/43s11!sU+fO4O4S3g!s\+r!u1$h!uh7!t;'i!sd+i!s8&nO2S3j!uA69!sQ+kO4S3l!sV&qO2S3m!t+9eO2S3n!s\&o!s;%!~+&!sO1cO2S3p!sO&qO4O4O4Q2W!wx=!s_'j!tc+r!tx,!v|$s!u968!sT+tO4S3u!s@+t!sY$v!t29f!s\+w!wW,2O2S3x!sQ3dO2S3y!sT&z!u<$!uk%2NO2S3{!uA?h!t5+|!t5,0O2S3}!uA43s10!sU+~!zE+pO2S40!t,8p,2s6!sY'41!sW&lO2S4!wT4bO2S43!sQ&!wR$S45O4S46O4!#x;-d!#3;,!#3S,!#w^$S47!~r02S48!#4Z4O7Q2~Q!$>:$3OO1S49O1S4:Q3^Q49Q3TO2S4;!#8M$4:g00nbS4<Q1AQ2UO2Q4;O3dQ2~!#>t$odS4=O2S4>Q!#?/%10DS4?Q3TO1Q4=!sR&1;Q1Vg011DS4@!$9r$4AO1S4B!tD$AQ1YQ!s?$Q3ZQ3[O4O2S4C!tR&Bg0120S4D!s{&CO3dg012aS4EQ!$?_%13jS4Fg0152S4GQ2L!{-=!s+$44Q4!w`%Q40Q!#30$!~{+|Q3eQ!~:&4HQ!~,3rQ3aQ!}H$4I!x,&rO2S4J!sG'!zr&f0O2S4KQ!zT%!|lE!#55$S4LQ3sQ!|=$4MQ!|0,dQ3xQ3o!{H%!{=2iQ3}Q!zT%!~v'!z/+mO2S4NQ!~B%S4OO4S4P!yl&!y6-s!#K\,2i271tpB0127!#<o$f0O5g0169S4QQ39Q1WQ2HQ3EQ2CO2S4R!s7$!#M|3!w80!vg-4IQ!vL4!{H%!vR%SO2S4T!vW0!u%C4i281z!u%$8Q!#>a1!vI0g!x>-l!vM,!#6&'!|w%4RO2S4UO2S4V!vY&O4S4W!tY$6!tY5!#>H/!#>@>!#>142!sA7!s%28!~=%X!#>%%4YO1S4Z!#>9'4[O!#>L24\!s95]!#>_%4]O2O3S4^Q3Ug016US4_!#>4/3XO1S4`O1S4a!#>4+!sy$!#>_05O1S4b!sI-[!sI-;!s8$!ty$c!sI$;Q4c!tH%dO4S4eQ3[!y<,!vz%!wq0uQ!#8n9!$-y,DQ1E!t3&fO2S4gO2S4!#7~&!|@$!#8b%{Q45!x3%i!#6O7!wD'47O1S4jO1S4k!v[+2S4l!#6H:!#68'4^O2S4m!#68&Q!#63$48O2Q4mO3dQ!#5{&Q4?Q4^!#5v-!#5^4!v<$!#5^$n!#5^&Q4D!s^&n!su$!#5T%Q4FQ!#5J4!|~>4V!|i+S4o!w=3!#3{/!w='4K!#4K%p!#4404O!sl%q!{w%l!#3U8!#3P&IQ4_p,2spQ!#I|'4dO3O3Q4hg017AS4r!sF&;!s@%5Q4Q!~,3!x/&!wX7!}4aF!sS:!#Hc$!$AK%S4s!|`,t!|m/!$GY3S4v!s95w!};'w!{q%xQ3UQ!}6+!|~0v!|~0!sA0u!|v4tO1S4y!|v'y!t'%zO4S4{!|vX{!x_&|!|S9}!#?|9!|C,S4~O2S50!|FExO2S51!|F3lO2Q51!|F4x!|FB{!|F'52!|F0xO1Q52!|F9!z}&!tz-!z}<Q4h!z{-zO3O3S53Q2Ng018JS54Q1:Q53!#4P+4g!$SV+4`O1S55O1S56O1S57O2S58O2S59Q2NQ!sc51C!t5$hO2Q57O2O2Q59Q4r!tS$;!tM$g018hS5:Q4g!sI%6g01:9S5;Q1WQ!#6%&O1S5<Q58!#61&BQ4f!sx&S5=g01:VS5>Q1WQ5=Q58g01;2Q1D!sL&3O4O6O6!}C9}!vY3!}CC2!}R4!s22F!s>42Q!$TV$S5?!|Y-5@!|l3!s$3S5A!||&5A!{w$5Bg01;US5Cg01<A!|h&!#Rd-!s{$!#;'0fO1S5D!sI-?O1S5E!sL'11!#SR$5FQ5EQ3>Q!s/$!t=%GO4S5H!}6&!vI&30!#F0$=3S5I!xM$U!#LL$3S5J!#:59!#4N-!s/$2QO1S5KO1S5L!un7MO2S5!$Io94jO1S5O!sS,PO2S5Qn010!s#$20000S5R!}oD5BO2S5S!}o250O2Q5S!}o35B!}oA!vE$!}o%T!}o/!s^$5T!#Ij$=`S5UQ!#;94!#:d@!#4r%!#:S1p,1Ff!~P:i291y!~U$9!wv%Q5Jg01>iS5VQ19Q50Q3KQ5F!s2$GO3O3Q!s?+!#^n%[O2S5WO3!vu-101Q5Rg01?NS5XQ5JQ4~Q5MQ5PQ3[!yM$GQ2~!v'$MO2!s1'PO2O9O4Q4QQ5JQ30!#N:$f0O2S5Y!v~&5Jf0O3S5Z!s3$Z!#HYA!s+6oQ3a!#Ai%^Q1:fsO2S5[!#M/14L!#M/+Q!#X3:4N!#9/$5\Q4JQ3k!sy+uO2S5]!sO'iQ4VQ3dO!#M0Gj!sy&^!#M0&!xJ4|O!#M,6!tb+!#T3%5_!#M>+!tb$tO2S5`!sq'1Q40Q3w!tb%!#IZ%!xl$f1Q5NQ!|13!yQ+v!#KN0:2K1pB112:f1!wf+Q31O3g01@[S5aQ1W!#8%&UO2S5bQ1W!#SF'A7S5cf0Q2DO2S5d!s_$!#LF$f0Q4Rg01ATS5e!s1%BfS5fQ4Rp-0!s%/!#j~$Q1LQ2`g01ClS5gg01DXS5hQ1Wg01EAS5i!s1&jS5jQ!s%$g01FIS5k!~v%lO1S5mO2S5nQ!s^$Q!sY$!sQ$kO1O2S5o!s9'kO2S5pO3S5q!u^$FhS5rO2Q1OQ2`O1O3S5sQ!#sp%Q2!ug$!s+&df2Q!#s]+5tf1!s5/uQ!#sg%Q2h!#pL8!#qm7g01GTS5v!sB7f4O6S5w!s`:Q!s[:5O6S5x!s[R6O6S5y!s[;!#sxW!#u$$;O2S5zQ2q!#uQ&4O2S5!#sp'!t]:7O6S5|O7!tHX!t=&p!t2&S5}!u7Yy!s+-pQ5{O3!uK&4bO2S5~O3Q2qg01H8S60!ui,!#:c%!$jQ$61O2S62Q11!#>g&n!s>%3!z%$64!v#B8O6S65O7!s$,S66!#x]&!v<_r!u#,3EO2S67Q2pO3S68!#xSG68g01H[S69Q!ur%62Q19O3S6:!#xB,Q2}Q34!#w,$!#vy$!#vp$!#vh$!#v`$i2;4__p!#v|$;i2<4__p!sH%<i2=4__p!sP%=i2>4__p4!s4$>i2?4__p5!s4$?!#3]9?f2Q1?f3Q1?f!$2R$?Q35!#xz$2S6;f5!$&|$!s:%0O2S6<!s6&1BQ1Bf0f1O2!x_$g01IBS6=Q61Q1dQ63O1S6>O2S6?O2f6!#x#&O2O2S6@!s{+!#\l$!t=%A!sl%_S6BQ6AQ!sr+18O1S6CO2S6D!#xk8!s+$;!s+$<!s+$=!s+$>!s+$?f0!uQ/g01J;S6E!#wG,!zJ&FO2S6GO2Q6BQ6G!tN,2OO1S6HO2S6I!u6%J!sw,1E!sf$Q6EQ1BQ2E!s7'O2S6KQ!sz%L!sz&LQ!sg'M!t]'6!$+O-O2S6N!s@'!$+f-GQ2CO1S6OO2S6P!wH,2GQ2H!tC$d!tC&O1S6Q!s5,S6!$J?&HI!t/&S!t+,!$eS$1!$nEy!s%+2Q4ZO1S6T!#F_4!s$QS6UO2S6V!vb%WO2S6XO2S6YO2S6ZQ6BQ2DQ6DO2S6[Q35Q6U!$/q&6\Q35!$01,!$$1&6]!y'%!sN+^Q2DQ2Cf6O8!$#<%!sM$_!#ze$30Q5cQ4R!#=j$6`Q31O3!|[+!sH+f1!|:%a!sF%6B!$$i$!%&q%6bQ6B!sI'c!s[,!sJ$S6!#>g$S6e!sU%Q6eQ6Bf3f!tV$f!s;%g01J[!si%f1n20!#@]&12!s-%0i2@1m!~Y$@i2A1n!s1$AS6g!t{&6b!|%$@!s+$AS6hf0!uM%f!tJ$iQ6B!u]'g01K;S6j!#EbTdQ3m!#Eb$5]!#EX15\!#ka,6k!#E[;!#FK%S6lQ5`!#kr$6m!#Cz%wO2S6n!#Cz&LQ4VQ3i!#E^G40!s|&o!#E^;r!#E^65^!#EM1vO2S6p!s`'1Q4J!#F@%O4S6qO4S6r!#S\$N!#E:'x!#E:-!#7=1!#7C0!#BO$!#BJ15tf2Q!$77$!yD$sO4!#B7C!#=\?r!x}$7!#=V$69!#?m&F!#3G't!#;7'!#<D&!#CFNQ!#B~=!#Bc<!#BH;5|!s@;65!#@Tc5{Q6tO3Q!#@I%Q!#?dC9O6S6u!#?d-!vC+!sX::O6S6vO8!#>:H!#>2$!#>&$!#=z$!#=r$!#=j$i2B4__p6!s4$Bi2C4__p7!s4$C!yo?6BQ6Af0O!#>90f5Q1?f6Q1?f7!#=y/2!#=y'Q6?O2f8!#=a-f:!#<{'!#=%O!s+$B!s+$Cf0g01KZS6wQ6Z!#>T&CO2S6x!#>e,DO2Q6[O2S6yQ6\Q6]Q6!$OK$Df1f9O;!#7T&!s-$:i2D1H!s1$D!s7%!v5$:!#O++4=O3Q!#O#$!#Nt,Q5d!s@$!sT$!#Ne$Q!#8J,6`!s^%!#8?16a!s=%35f1!#7M$z!#89&{Q35!#A[$S6|!sU'!t2%S6}!#80&}Q35f2f3O2S6~!#80'L7!#80>!tq$9i2E1x!s1$ES7!xO+{!vw$9!s+$ES71Q6i!ve$DQ4RO2!#a02!#4R&Q!#4R4!#kMB!#`p7!#>f1!#>o0!#k;,72O1S73!s6,4!#>-37!%'l3S76!#a@%76O2O3S77!#k>/!#a9-!sd$!#a9+!#a1-!t:$!#k>/!t\%8!#k>%78!t'%9O4S7:!#k>/!s+%!#:R-6mQ!#9~-!#u012!%<6$F!$8c$7;O1S7<O2S7=O2S7>O2S7?!#:W/6q!$+Y;!#`{+O2S7@!#9K6!#`g/77O2S7A!#`g2QO2Q7A!#`g277!#`g@!u~$O4O2S7B!#`g-!s^$7B!#txD!s+6|Q4J!#>a$6p!#>a2^!#>a,7C!#>a26oQ5]!#>P$7D!#<}%xO2S7E!sf'_Q4K!#=_%!#]0D!#@7$S7F!#>P:4L!tW%G!#>S26l!#>S&S7H!xw-1Q5[!xF+S7I!xC&!w|-y!#vY=a2!#n\+79O3S7JO3Q7>Q4r!sD&;!s>$!#l:%!$Es$1LWS7Kg01M^S7LQ3:!sL&2S7MO2!u%$!$EA-Q!zF%N!#5F%6S7O!sp%Q2<!sS+Q7Kf0Q!sf$!sP,!sM&!{J,;!sH$O2Q7O!$Dg%7NO2!#of22!t>$P!sR&S7QQ5:!sb+!$Cn&7Q!t7$!$Dx&7KQ2<!tN,eQ7Lg01NCO6!#q~%7LQ7JO3S7RQ4rQ7L!v8+!sw+RQ7N!$Dg$!$,#>!yy/7DQ!y^/7?!y^+S7SQ2WQ!x=@!#z[EF!#64<!s%$!#5m-!#MM3S7U!s95V!#5m&V!#4h$W!#5m/1dQ1HO1S7X!#5Z,U!#5u/2;!sA-T!sA&!#5W$Y!#5W/!ux%!s2&!{u-!{d2!#5]$7NO2S7Z!{o+O4S7[!$'>=!v@-2RO1S7\O1S7]O1S7^O1S7_O1S7`!um,aO2S7b!|a7!#5_0WO2S7c!#5_17@O2Q7c!#5_3W!#5_AY!#5_'d!#5_/WO1Q7d!#5_WiQ5[!#5_%n!#5_16l!#kt<7FQ6p!#kc-yO2S7!$F'&5\Q7?!#4h%O4S7f!#M-B!#72$S7g!#5\:5_!sp%h!#5\3o!#5\+i!|K,41!#7'-!|B'!wv,z!#5Y5!}f$f0!#zD7!yR&!x`7!#zDH!#@C1!s28!s8'4`O1S7!%Og%S7k!|}/l!}83!s$3S7m!}H'm!}H%nQ5Cg01OH!}#&!}B0l!}B0!#@T/k!sA,5F!|?0!tj'O1S7o!#zP%7o!t<%pO4S7q!}o&!vU&!#zP&P:S7rQ!#zS$7NQ7>O3O1S7s!#y]8!vd/!#zC&S7t!s,%!$/R'S7vO2S7w!#@D5!}f/xO2S7y!#zA17z!}wEnO2S7{!}w3bO2Q7{!}w4n!}wBq!}w+|!}w0nO1Q7|O3dQ!#z<7!|O/!{i/!{X27Z!{X2!#z<,!{W5!#z7&7s!#yq%7b!#z2+7p!#z2,7bQ!#z#57zQ5XQ7sQ7aQ7vQ7x!#yz%7p!#yo%7v!#yz'7x!#yz+7sQ30Q!#yp'7sf0O3S7}!s3$}!#[4S5_Q6p!#yp-zO2S7~!#4z17g!#ypE5!$G#%80Q7e!#53-|O2S81!#3x+7?Q5^O!#CfF5]!sy&2!#50:6lO!#yp>!#7D%S83!#[I1{O2S84!sq'!xk$5\O!#yp67wQ!{`3!y,+}!#yp0F2K2pB112F!#yp'7s!#b'$!x7%1!$aP72Q!$`s+!}%+85!{I%1WQ85!#Bg%7NO2S86O3S87dS88Q87!$IC%86!#Rk+7rQ5cf0!sZ'>O2S89O2O1S8:!#zl-1Q85f0!#S+'!s]$Q85Q!sS';!u0%!#St$89!t/2!sc%!sO$<!#{j/g01PXS8=Q7=!#fS$8>g01Q8Q7=O1S8?!t?6>!sn%@!#};&RHS8A!sL4!sx$!#ilS!s%~!s%3!#jH&S8B!x=3!s$QS8CO!sMH!v}$EO2S8FO1S8G!#hR$8H!vZ&8F!#WY$8I!#WY%8IQ8H!#WP'RcS8JQ8FO1f0O4Q8IQ70Q71f0!w5$Ef!sr$KQ35Q8EQ!zN%!$NW=!s+47FQ84!#3a,p+01@O2S8L!$T_2!}d'6!$^7%8M!#3uE7e!sS&N!~1&~O2S8O!#4#,p+01BO2S8P!s\&82Q7?Q83!#4&G7~!t-&Q!#4&:80!#4&?7E!sg&R!#4&0p+01AO2S8S!st'1Q7ZQ7g!#4,&S8T!#Ae$w!#3o&p+01C!$=-V!sG2!s>+8!yZ,UO!y}D!#Kk&8!#Kk$8W!#AI$SDS8X!#ZD58!#Kh<17!#AL82!t6$Y!t=%Z!#AJ%8Z!t=%[O4S8\!#AJ%!v:&!#<k%rg01T6S8]!%]$&Q2<O3O1S8^!#@`5!}f21FQ5K!uZ'_O1S8`O1S8a!uq/bO2S8c!#AT6!#Ay+8dO2S8e!#AT18f!x+8!#AW18WO2S8g!#AW2wO2Q8g!#AW28!#LPA!vC$O4O2S8h!#AW-!s^$8h!#AW;!s+;7gQ81!}x%8S!}k28R!}Z=8QQ8L!}?2CO2S8i!|23!#?b%S8j!}P$0!}PH!#3\%S8k!}P<2!}P78N!}?+!~q+!}2%!~q'!#C~2p+01D!#D%<rQ!z7-7LO3O1!#Cz&w!#D;+8[!#D;-w!#D;68fQ5XQ8^Q7vQ8bQ8d!#D;%8[!#>w%8b!#D;'8d!#D;+8^!#D;/8^f0O3S8l!s3$l!#D;S82!w~$!#7X/DO2S8m!xk3k!xk'S8nO4S8oQ!$pC@}O2S8!xZ'qQ8i!#a9$8r!t7,FO2S8s!wq,7?Q8M!x~IO!t#&t!x~<R!#7P?!{K&S8u!#7P4EO2S8!st+!yD%j!#7N&w!#DZ18cQ!~f3!ya/G!#D]0G2K!#q+$G!#D]'8^!#D]-2;O2S8x!#D5%2;Q7PO3S8ydS8zQ8y!#D&%7P!#By-g01TcS8{Q2D!#B~&|!#C|02;!#C|0!sR$!t:&}O1S8~!#?,$90Q8AQ90!ti'}!#?3$9!&,:%Q91Q9!#sH%Q8JQ8}!#?-%91Q!#px18{!$%n%92!sj$g01U@S93!uO%f2f!t=$4!&-<'95Q!sC+1!{9$96O!vA+{!$&Q%97!t_&8!t_'8!s],3f2O3S99!sz'g01UY!#qOD!#qJ%9:!u9&95!#qJ/9;f0!vK%!u%%<!t?+!va&3S9=O1!#A^P8NQ8m!}+2HO2S9>!}+$S9?!#Aa5!}^&S9@!}@+9AO4S9B!}@<8P!sY&C!t6,GO2S9D!}C%9E!s>,JO2S9F!to'q!}C$!sJ$G!}FGi!t7&H!}F<uO4S9IO4S9J!}L=S!sm&K!#]:'9L!tq,IO2S9M!s}'!}O%QO4S9N!}R$9OO4S9P!}U$8c!}</K!#u}P!s/'56!#>V,9!%'Y49R!#A\%9RO!z:$S!#fI3F!%&D$9TO1S9U!#AL+9Q!#\50!%'1&3Y!sp%V!#uF%!#B$%;!}c$O3S9WO4S9X!#u>5!xu59C!vd$!x3$YQ9FQ!x9,!vI%Z!#f]:FQ8aO1S9!$nc+2S9\!vp8!#@k19SO2S9]!#@k18cO2Q9]!#@k29S!#@k@!u^$O4O2S9^!#@k-!s^$9^!#f=V8QQ8v!}0%9M!|{&_!|{,9K!|j,`O4S9a!vs4HQ4K!#@w1KO2S9b!t0't!|I$!{U$c!|IG!#u#%9d!|I<qO4S9eO4S9f!|I3!xR&!|8$gQ!}v+!|'&!xi$h!|'%i!#:W%!x61L!#u0>0!#u0+9WO3S9jO3S9k!sA%!$d%$9k!#sb,C!zd%2!sG%!#uV$0Q3;!sd$g01V:S9l!%'7$1O6S9m!#g`7!zU&!z-:!}xI!s+$2P!}`,n!}s5o!}s'!#e^$9p!}s63XO1S9qO1S9r!}s-nO!$bP2nO1S9s!sI&9s!sD$!}b%t!}bB!}Q%!y'23!#RH%9u!#7-&O4S9v!}s/w!}s8FQ!}k1x!}kHpO2S9y!}k29\O2Q9y!}k4p!}kBt!}k+z!}k0pO1Q9z!}kE!}&8!#4w'{Q!|x+4p!|x'!#5,'!{K+x!{KL1Q!{=%|!s3%!{=&|!#{X1!%8m%!{G-1!{G&1!{G'Q!{B%1!{B%}!{B9w!tm6!{BOF!s81!s%%fO1S9~!{<$:0!{I-:1!{\4:2!{\&:2!{\$:3!{\0!{%+1dQ!sd$!$0c55D!s`%4!{G%:5!{G6!w~&!#@U,9@Q3x!#PK,9vO4S:6!{6+:7p!#yb<FQ8`O1S:8O1S:9!{F-::!{FG:3O2S:;!{F3xO2Q:;!{F3:3!{FA!uf$!{F$:<!{F/!s^$:<!#:3J!#9l14K!#S_3!{Q/!~f&!{Q$S:=!{T2!u|1!{T@2!{T%:>!s3%!{T%:>!$4s/!{J,2!$-C-!{J-2!{J$:?!{J8!x8&!wa:!{JC!{V1!{51!$sD3S:!$s4&:!$s4$:B!#7k32Q9TO1S:CO1S:!#]I,:!$s=&!{/+E!{/0!zZ%!wE&!#F1<3x!#7P$:F!#<w':GQ9MQ!#Ek$!$8/;!{,,S:HO2S:I!{0HBO2S:J!{02::O2Q:J!{04!$qvA!ug$!{0%K!{00BO1Q:K!{0Z!~D+S:LQ3hQ:=O4S:M!vk-!#@S34p!#T3'9FQ!#@?$!{A'I!{AC!{1'!zL+!$4_0:HQ3[O2!$5k6!#Fq1!#3d$N!w],OO2S:P!$5`'!$5D$:PO2!#Zw%:IQ5WO3S:Qg01WF!t9+!$4=&:QQ:P!$4=>!v4;:G!u~,S:R!v%A!|_4!#8t-!#g342!s87!sA/!s%-!|G%!&=w3!s$9S:!$4m4:U!}U'U!}U%Vg01XPS:W!}W-3O1!}L-T!#9k+11Q9qO1S:X!|H0!s%32Q!~:%Y!tb7ZQ3>Q:XQ:!#h#$:[O2S:\!#:P5:!$CU&:PO2S:]Q!#6d&:RO4S:^!#:<?1!w$8FQ!&U/@S:_O2S:`!{H:S:a!~Z1VO2S:b!~Z3IO2Q:b!~Z4V!~ZB!#g^':c!~Z0VO1Q:c!$}R$Y<!~V9!vJ,QO2!vG0!vD$!|++3KQ:X!s2$[O3O3S:d!~'<!t7,!w1&!sRE:aO2!#OfTkQ8s!#Of%F!#ci19C!#4k-eQ4!#Ze09d!#E\&!#O`+LO2S:f!sG'!#=;$!%HD$:g!#O`D!#Q?$S:h!#O`;tO4S:i!#cN-:G!#G#,!#OL$!#G#%S:j!#30&!vZ0M!#636QQ:Pf0O5!#m4>:eQ:]Q!u?'!t+'!#jI0!t'59Q:dQ:`g01ZGS:kQ:HQ:_!}9$!#iP&:_O2O5O4!#7V$2NQ1:!#6[$f0!$%7%:f0Q2NO3!$E{&!sI$!#_[$1C!%JR%Q1TO3i2H3sp!#`X$Hg01[O!&gy+!$VQ+1DO2S:lQ6BQ1Dg01\BQ19O1O2O2g01\kQ1Ap+01O!&=T$fpO5!s_'T!sH$^7Q1Tg01_BQ1?Q!so'!$mM$g01_iS:m!%6q$:nO2S:oO2S:!tP&!sT,DO2O2S:qg01`GQ:lQ:p!sr2Q1Wf!uB%EQ6CO1S:rO2S:s!tS$a0!sZ$lQ2~p-0Q:l!vJ$!s1%Q:lO3eO3g01aVQ!$[C'!su/B!s=%g01b;Q6cO1!#d+-Q1DQ1D!we&1DO2Q:oQ:sg01b!&gN'!s%-6=!t%/!s19!sJ$Q1W!s{%g01c?!tP+cbQ6=!#ep$O4!yM&@!s+$AQ61Q61!tX&61O2Q:nQ:rg01dFg01dkS:t!tW,:mQ:m!tO::t!z,'mf0O1!t5&EQ19Q6C!t/'CO2O<OBO<O6f1O4Q:q!$^|&!$ej16s!%$dX!$aU:3O6S:u!%sqC69Q!$y>'S:!$erF!${8E!%sl'!vh%SO2S:wO3S:x!t8+y!$|HB:y!t9A:x!u20O7!$d8I;!wF'?f1Q6Bf0!|F&!}G'Bf1!u$&z!~@0Bf2!s>&{!$w%$:{Q!$y:1!$c=0;f!|G$1Df1f2O!tc%5i2I2H!tc%IO2i2J2H!tw%J!#4+-Q2N!#4,%e!$bW$!{1$6!#4O/1!sH&g01eI!#D%'g01fPS:|Q:Pf2!&\s0pp!%ns&2p+01D!sF$a1p!&\pMlop+01OOD!#xHHqQ9>!#;P$:f!#;P2d!#T[,:]!#:]9!#<6$S:}!#;^4NO2S:~!st'uQ7?Q9@O!#x$F9D!s|%;0!#;[4!sK+!#yX$2O2S;!$$;%3xQ9K!t,$;!$>u&:G!t^,MO2S;!%eY&!#;}%tO!$=R-!#Be0O!#:u+g01ge!#I0%!w}2+01N!t+$p+01L!x41!x9&!#~f$>Q7!sO$Hp+01Gp+0!w{$!xXR+0!#:E$@f~f}!xf,+01O!xk$fd!#xl%1T!s+$Q!#:u%P!sD%0O!$m|$8!#<C/!sL2Q1T!sM&Hftf2f1O6!{7&!w3$3!{N%!t4-!$|Z+f0Q1dQ56O1S;4!}/%!t<4!$}0-TQ!sM-H!$ug@f!#6{Z!$tA;2wQ5x!$q~/!&'|D!%2J&!&'}&:wO3S;5!#6F%;4O2S;6O3!#5I&!$rWT!%1$5Q36f3!#5W%f1Q2HQ:{!vW+1!$q@=!%/1$6\!s+$y!s+$x!%+},E!%6z$;7Q6?O2S;8Q6ZO!xR$9O2S;:O2Q6^!&%~&fOO5!#5w$!y%&!xw-!xI,g01i:S;!%&@';<!xI/!#<Fr:u!xcV!%<UD6UO2S;=!%;>0;>!yC&!yE-;>!#:nIB!$wz,!v$0?f1!xT,5Q6Uf0O2!x[%!#;6$6U!%+z+!#:X-!xO%!s+$=f0Q;:!$uz$!wq2Q;<e!wu%f`f\fXp,4APPDfPg01j?S;?g01kbS;@!$y26!wl~!wlD!$~lV!}sF!%<L+1Q55O1!}_+S;AQ5|!$}p5;A!xQVB!$}M+!vw7!xc-!%<;,35f0!%9<+55O1S;BO2S;CO2f5O!$|s'!~c%;C!y+C!s+$!%:r/!~[+;7g01mBS;D!#Av$!%9=$!%8y$6SQ!%9I-!%8C$;;!sO&J!s+$!%:-$!$Ps$=!%9r/4b!#p-$3!sH6!sq%!#3y$E!sK,5!sd&!$~D$;F!tM'E!sZ'2S;G!su/!sV'6!sV$H!$0N$;I!sF0HI!sF'J!sF&K!v^'S;L!vk,!vs+6yQ;<!%#N&Df1O7!#D<&K1B!s1$Kp,2RI!#;?0!&8J%!#;E+!#5N%!$65&!#5t0!sT2Q1T!#5}'M!sX&HQ!&C$1!~0%Q;M!&Bm2!#;d<!|+\!#5C'!%/kG!&?H&;5!&?H%!si$!&?K+!#;@F!uD'!{d%!#UQ$5Q1Bf0Q2HQ:zf0!wc$!s7&!#P<%!s$$!#;9-!&=C+O!%+?$5O7!#:C0!vs'!&GF1Q6OQ2HQ6RQ6OO2!w$$H2!}h2!}w7W!wL;!%R?-cQ1Wf4O2!%RF-f1!s>&3O2S;NO4S;O!#@eZ!%5Lo6!#7J;6v!t6<!#R48;O6S;P!s[R<O6!sXR=!sXT>!sX=!|'Gs!#8y'Q!smY!|E$6t!%R7,!%;z$;RO3S;SQ2qQ!%TyC?O6!%97-!#:O5!ti:;Q!~3Hs!~3'SQ2s!~3+!~O15{!~O&O!%QRRL4__x!s4%Li2M4__x!#F{$M!#<3AB012B!s+$Ci2N4__p8!s4$Ni2O4__p!#]Y$Oi2P5__p1!#[E$P!~$O!%:u7f8Q1?f9Q1?f:Q1?f;Q1?f<Q1?Q6|!#:E%!#Vs$!x:'f3O2f=!#9U4!#4t$?Q6z!sZ+2HQ1Bf3!sb-!sL&!&Ke%4!&Ke>!s+$L!s+$M!#>8@!s+$!%<%%!s+$N!s+$O!s+$Pf0Q6VQ6NQ6MQ6JQ;8Q6xQ!%;y/!#=P,6QQ6!&w4/fOO?!#6n&OaQ4GQ!#W|$3!#W|?E!sF$!#W|VPf0OEg01nFQ1:!s%L=!sSR?Q33Q4Gf@Q2LQ2MQ:PfC!&JB,>f=f<!uM,Q2!'6H,f6f5!u^+U!s]$!u^Ef4f3f2f1!&JF$g01oOQ:PO1S;T!#W4&f0!#k$,!&s`$UQ1LQ1XQ!'NB'2H!#TS%CO2S;UQ;4O2Q;UO4Q1`O3p+01`f0!&yy-!s80cQ1!%Ck%Q!s0$!#?\%UO!&ip'S;Vi2Q2m'!|j$Qi2R2t!%D{$Ri2S2t!%\%$Si2T2t!~3%Ti2U2t!~M%Ui2V2a!%EE$Vi2W2a!sb%Wi2X2a!sb%Xi2Y2a!sb%Yi2Z2a!sb%Zi2[2a!#3Q$[i2\2a!#i-$\i2]2t!s>%]i2^2t!s>%^i2_2t!~b%_!$Ws1f1!&e@$!y$O;V!y',A!y',D!y'-?f>f=!y'1!y,0!y'+V!'4E$!y'E5!y,%!&PK%!xy-1!xyNDO2S;!#W<$Q;W!xy-af1!xy2!s8,!xy$1!xy+1!xy&WO!&nY8fB!vp$!v=%C!v=,F!v=-!'06'!v=,!'?j/!v=+X!s]$!v=F!|y$f4!v=53!v=NGO2S;X!v=&X!v=-df4!v=2!s8,!v=$4!v=+4!v=&XO!&nu-!tB=HO2S;Y!tB&Y!tB-ef5!tB2!s8,!tB$5!tB+!#_#%;YO!&o<6fF!',O'!tR:JO2S;Z!tR&Z!tR-gf7!tR2hf8!tR/8!tR+8!tR%!sw%K!#qz$!us&!sb'if9!sb/9!sb+9!sb/L!sb%!u;3J!'&0,+01kf;!sr/<!sr+<!sr/O!sr&!sN+=!sN+=!sN/PO2O!&lM2fN!&~<,?!s^+@!s^/S!s^$39!#{n%!{O%T!'3'7!{O+!',@,f!#fo+f!'$a$!{OE!'9a%!{O5A!$8+,4G!uC30O4i2`3ms!#7U$`Q3^!xz01k!$4h2!'W>-S;!$+E$;\Q1;Q1XO1!#Al6LQ2`Q5g!%xr$g020TS;]!s1%1=S;^!sK$!%iU';_Q5nO3!%yH0lO2S;`Q5q!$ia$!%y0/!#Ml2df1Q;NO!%]Wapg021^S;a!#H^+:w!#FI'!%]LZx!#J0Xs!#gw+6tQ!&n%$!tV&!suV!#c8%!#Kn&Q5y!#J90g022ES;b!u99|!#dHF;[O2!#i{,pQ;6O3S;c!#x0R!#={$L!s+$!#dL=!s%$!$eo$0Q:{!~`$!#^k'2Q2Hf3!%ka%Q!#dn'2!#^l+g022iS;df7Q35Q;[Q2Hf2!#kj%eO!#xe<!#H,-!#e?23!%/{%fVO2S;fQ1kO2S;gQ;:!#jJ,Q;ffTfr!%m'&g023CQ;d!sc,UO2S;h!sc$!ti+Q;h!#lC%O2O1S;ieQ;ig024DQ1A!#7r5;f!uA&jQ;f!#7k%S;kp+023fCQ;fQ1Lg025NS;lg026P!~b$WQ57O2!s1&2;O2Q2V!xb&!s-&;\O5Q1OQ;lO1O3S;mf;f7g027RS;nQ!#_n';jQ1BQ;!&>N$S;oO3S;p!sE-f!sE&2;O2S;qO3S;rQ1?g027mS;sQ1?Q;sQ;dQ;g!uy&;j!#E>$tO2S;uO2S;vO2S;wO2!sP$nQ;pQ;w!$'<%;oO2!s:$rQ;vQ!&?k$;qQ;fg028IS;xQ;fO1O4!sJ$sQ;uQ4Q!s2'tQ4Qf!$y&%O4Q4QO4g028j!vq$kQ;mO3eO9g029l!#9u$!vo';mO5g02;0!s=&4fD!#\@1ftf8O7!&|}%D!&|}52<=S;y!sf&5fE!y#&XO2Q;m!'+$$f1f~Q32O:!'+?%E!'+?'!s_+6fF!s_&Y!s_&xQ29f!#yB$!sb%2Y!sU,7fG!sU&Z!sU&kQ20f3p+01I!sU&Zg02=O!z%9!sb%[O2S;z!z3&{Q;z!z3+|p+028fH!'Yh$p+01bf@f<!#ws_!#67A;aQ!$-%+;}!#XMC!#5L9w!#7HG!$/S1JO2!#XK,g02>_!sj7O5S;~!#xRQ!vP+!$tt%!#d%$1!&qQ$<0!|D$df3!#5V$!$//$J!#EN%;s!#x]<!#4g%BQ1KQ2TO2!xC,\O2S<1!#4#%Q<1Q1DfZ!$/1&!t=%!sa+g02?CS<2Q!&8F&!s%~!s%`mO1S<3O1S<4O1S<5O1S<6O1S<7O1S<8O1S<9O1S<:O1S<;O1S<<O1S<=O1S<>O1S<?O1S<!$V$%S<AO1!s$l2Q;{!#8C%zQ1K!x$+eg02?cS<BQ;|Q1KQ<2g02@nQ1!$hN$3e!~m+!|t&O4g02B6!~@&9fIQ<1Q;m!'5#$f5!#3I&!'5>$I!'5>&g02CH!~C?]O2S<C!~C%<DQ<C!~C'<Ep+02:!']f&p+01\fBf>!~C_!}n~Q2q!#3#+O7Q!}@]!}+3:z!|}NT!vx$K!'ki$<FO2S<G!w3,^O2S<H!w3&IO2Q<HQ1Df\!}65<GQ<D!yN%<C!st$!yN'Q<BQ<EQ1TQ<F!y=%2[g02D\!'V6%p+02;f!wv$Yg02Ee!xi3<IQ<H!xT+JQ1a!sY&!sF$?Q93!#B;%1_f0O2!$<?$1D!#@5$!tR$g02FoS<K!#w?-Q!&/O%!#;D$2S<L!s8%!#w<$<M!s4&;HO2S<N!#Bg-g02G`S<OQ61Q6>O2S<PQ6B!sa$1O2S<Q!so'>!$=;$2;Q6?!#CR0S<R!sK'!sY$SQ;sg02HHS<T!s}%f!%-X$000i2a2Ha!xc$aS<UQ!sS$!sd'!s~/!sF$VQ!tg&!u-$WQ!t\,H!t\,I!t\3X!s|&!tL&H!tL,!tF'Y!tF1I!tF3Z!tF&;BO2S<[!tF,;B!tF+!#~Q/!tF$\!tF0;B!tF5]!tF0!$#;1aS<^Q<KQ7=Q8D!$Au'7=!s1+!s<-8EO2S<_!tN/!vI'!x_$`Q<QQ<M!vA'D!ty3a!vA1C!ty5b!vA1D!ty3cQ!z@%!#~9&!z@,HI2O2Q!z2,JO2S<d!z22HlS<e!#~y/<f!%0u+6C!$#,$<gO1S<h!s<%!sT'1Bg02IMS<iQ6Cg02IjS<j!sq1kO2!tF$O3!ug'lg02JGS<m!sO1n!v@'!s4$oQ1?Q<dQ6BQ;J!$K0$!ul&S<pg02JnS<q!sg1rQ6B!t}&2S<sQ1?!s7&;J!#9n%J!$kc&!so&tg02KUS<u!so1vQ<g!ut&<k!ut$!sW'wg02L;S<x!sW1y!sW,;J!w>'!s[+zQ4Qg02LaS<{!s^1|eQ<|Q<e!y~'S<}!w?,8!%56%<~!%70$1WQ7=Q1BQ<iQ8DQ<j!s\+=0O2!zE$!tB+=1Q<m!sF,!|6'!s4%3!vy$_Q6BQ8E!s:$!v0+=4Q<q!s^,5!sJ$!$o9$!vm&8D!t8$Q!%QZ$!vm0=6Q<u!sc,7Q<~!u-&=0!vd/=8Q<x!sN,9!sN,8EQ7=!sN,:Q4QQ<{!sQ,;eQ=;Q!zk%!$/-'=<Q!zU/LO2!vC&6CQ!zK%!sQ,=O2Q;H!vG/>Q!zF%!sJ,?Q!z;&N!z;$H!z;1=@Q!z6%!sW,AQ!z'0H!z'&H!v<2BQ!y~%!s_,C!yM,==!v@0DQ!yy%!sR,E!yy-H!sA&!sV,F!vH%!sY1GeQ=G!#]O=Q!&WL';`Q5p!#\w'S=H!sP=]!s+$_Q;`O3Q5o!#]T5!#]V4!s+$;N!$+=2!s2'!&WWZ2MlS=I!sYN!#~FF5{Q2z!#~;%s!$23HsQ69!$$N+O7O6Q5x!$Vja2pQ!#`7'5{!#`78!uZ9!v0n;c!u}T!$5_'!u}$!#EQ$!#^VU!zs0!&Oh&37f1!#Bd$1!#~p%6w!{g%f3O2!#PF-3!#PF%!sb,;e!sJ$6f!s\-!#FG0!#FM6L!#FS';sQ1DfO!#F<%~O2fNf|O6!#F'+!#DZ'!#Fa'}O2S=JQ;4O2fN!u-%NQ=J!#Dl,ei2b3H1!$;v$bi2c3H1!sy%ci2d3H1!$Eb$di2e3H1!v^%ei2f3H13!s3$fi2g3H1!$7a$gi2h3H1!vy%hi2i3H1!w4%ii2j2H9!s2$ji2k2H!#`,$ki2l2H!tM%li2m2H!tL%mi2n2H!tK%ni2o2H!tJ%oi2p2H!tI%pi2q2H!tH%q!s+$I!s+$Ji2r7__sat3!sC%ri2s!s7&!s`%si2t!s7&!s}%ti2u!s7&!tB%ui2v!s7&!t_%vi2w!s7&!t|%wi2x!s7&!uA%xi2y!s7&!u^%yi2z!s7%4!u{%zi2{!s7&!vA%{i2|!s7&!tx%|!#BT,E!#l<$NPS=KQ1af0O2Q=K!#PJ;`O2S=L!#s^$=L!#Jq%!$KE1Eeg02OUQ<JQ1aO2efCO6O6Q2\g02PYQ1A!#Kz&<fLp+01Vf@O6!'up,LO3Q5>Q1:Q;TQ:Pg02QbQ:O!#Q34!#6V$!$@d_!$cq%tQ1WQ:OO2S=M!~cH=M!$c>1!~X;!|;';!t,$Q6BQ:O!$bP%f!sO%5Q8xO3O4!~6$:Q:PQ;T!%p'%!s4$1:!'bD7Q:Pfb!#tF,!'dk'!#tF+!'lJ/!#tF&24!s]$!#tFE!'qK%!#tF$!%zP,!$^3,!$[K%6Q!&nx,faO2!s3$QQ1Af!$\b%!$\D'f=Q1Tf_O6!sF&N!#v{%T!#vt$!$\_0f!$\\,!u{<1!'oR7!u{+!'kM,fV!u{+6!s]$!u{F!'tL%!#wC%:P!u|+Q!u|/i2}4POST!{f$}!u`$H!uw0!uW&!'V_2Q:P!'V]0^f]f\!u71!'qZ/!u7+5!s^%!u8F!'v\%!u85P!%6&J!%+X-!%$M,9q!#^92S=N!s95O!%'b%=OO2O3S=P!%>H;!sd$!%>H+!%G1'9rO!%Ff'=Q!%>E;!$gN7!$g%$QO2!%XU,fWO2S=R!s8/\O2S=!%hW$S=T!%Xd5!$gI&25!sq+e!$ipB!t%%U!sW&S=U!$iw0f^O2S=V!sV&9!'Qw%fYO2S=W!sl3S!sl+XO4O4S=YO4S=Z!$jDA!sb%V!sb+[!'Iw'=\!%#'0!sO$ZO2S=]!se3T!se+^O!%cr5:F!sN%!&Bk$=_!%:;$=!$#v$:f]O2S=!'YD&!'JY'XO2S=b!t83R!t8+cO4S=dO4S=e!ue%fp!%:~9!z0,2S=g!{C5O!%:x0=PO2S=!%o&&!%/D'PO2Q=h!%/D2=P!%/D@!zK$O4O2S=iO!%/D,!s^$=i!%V7V=cQ=b!yw%=a!zN&j!zN?!'U^'=k!%Cd,!zQ2=[!z92_O2S=l!sD&9uQ=]Q!xL%S=mO!$q2B!|I&S=n!ye,o!ye6[O2S=pQ=U!yM1=`Q!{\+41Q=WQ=XO4S=qO4S=r!$px'!x;-Q!%,q5!%M_&!%Lp9!yG&!y$7!%DIE2!sA12Q!%8D$S=s!#50-t!#5C4u!#5C&u!#5C$v!#5C/!%zi-!sd$!#5C+!%Da':D!#5C,w!#5C/!~M5!}|3x!x4+xQ3{Q=eO4S=yO4S=zp!%9O<!ud$8_!u8%{O1S=|!|c/}!|cEvO2S=~!|c2=gO2Q=~!|c4v!|cBw!|c'>0!|c0vO1Q>0!|cK!|D/=k!#7T0!{J7!{$24K!zv-!zT/}!zT@!%DT3!zT2z!sk3!#<sT!s2$!%gY/>1!zG4>!%T-&>2!zG$>3!%Kw2:SO1S>4!zO,!sl$!z9$V!z<%>!%Sx<!#;i7=_!#;_/S>6!w4&YO4S>7Q2WQ!zJ$>8!#7r9!z50>9!z5D>3O2S>:!z53}O2Q>:!z53>!%SvA>!%Sv'>;!z5/!s^$>;!z5W4p!z5T3x!z5&S><!z82!v/-!z87!&Wb$2<!%T#$>=Q2<!%S}%>=!%Km+7P!#`;%!%T8,!%lc%2Q4rQ2<!%T1'!&Y@$!sA$!'Ho8!x6&!wo7!%T+KFQ!#6Q+S>>!{-5?!{-'?!{-%@!&es0!'sA,!sd$!#Dl,!%ol&9U!#6O+>A!{90!zS%!wO&x!%A3/=aQ=!'?&%S>B!#6;:FQ={O1S>!'{P+>DO2S>E!zzE@O2S>F!zz2>9O2Q>F!zz4@!zzBA!zz+G!zz0@O1Q>G!zzQ!}m+mO4S>H!v@,!zP%!sW/:FQ4K!%SW$=VQ=!'cS%!y+%E!#=T@!%lL%!%kb9!w8&!vf7!yq:!#5x'!#6/72!zF=2!sJ1HO1S>I!zD3J!s3/K!sD1!s$5S>L!zt'L!zt%MQ5Cg02Rl!z[&!#6v/KO!&:2:!tF$2!&TX7!uF28!%QL6>NQ!&:M$>N!tU%OO4S>P!{i&!w&&!&37$8]Q19Q2<Q2<O3S>Q!#>h<!t=$7!'g&4>RO2S>S!#7}5!|+/TO2S>U!&:-1>V!|=EMO2S>W!|=3EO2Q>W!|=4M!|=BP!|=+X!|=0MO1Q>XO!&:':!{s;:G!{e3!#X|,!{d59!w:37L!&7''>E!&7D+>O!&7D,>E!&7D6>VQ5XQ>QQ>DQ>RQ>T!&7D%>!&jS$WQ!w\%Y!s4'T!&7G+>QQ!&7G->Qf0O3S>Z!s3$!'ONT=UQ=!&T\/`O2S>!'ON+!#3\&!sf6]Q=W!#Jo$>\!#Km'43!sE&9uQ=aQ=nO!%=lF=!&TD%>]!'0V;!sQ+!#M|$S>!#R31:GQ3_!sY'1Q=SQ=[O!%=X-!&6P&>SQ!{03!xc+!+ZU/i2~2K!#k-$~!&6M'>Q!&6M$!&6,:8{!${3$S>_!&5z=8{!#=:&S>!'8J89!+;}$Q94!#vA%>aQ9!se'97!&6N$>b!#m?%>bQ99!s2%g02S^!&4EC!%Me%S>c!tG&>a!u_$!'7n&>df0!tq%f!t7$!&q;$W!u+&3S>fg02T>S>gfWQ:P!+FG$p,2a0!+IJ+!#Gx$2<!#^0&!#^P&g02U]fWf>f7!$a^%Gf?f@fAf=O;O!'',$~!s+$!s22012~!wM,4=!wM>>_!sF$!wD9>!''D%9:Q9;Q>eQ93Q>fO1Q!'::U>^Q=V!|N&p!|DJ!&44$!#U0+!&p:&9uQ>[Q>]!|AI!'Z<&!|>C!~<%!|;5y!sV'1Q=lQ>!&]A0>!+:1+W!{z/p-0!#l>D!#yE9!%QHX;aQ5z!#yQ1g02W@!s]7O5O8!'68B2O6!#x?A;p-0Q>f!#wd+1!#p4,;f0Q6w!#pI$!'3/,!zo<n0112601!#8H$f0O1!sJ-6OD!s$'!sT$}fbfaf0!%3h%}Q;Tf0!#wk%Di303WM!sd$30i313MU!s3%1i323STP!s3$2i335REAL!sB%3i342FR!s2$4i354GOT!s@%5i364SHB!s4%6i374LAY!s4%7i384WR!v3%38i393dCC!s3$9i3:4dCPQ!s4$:i3;9diet_hull!s9$;fQf=O!$ra$}i3<3MI0pB013<!#4C$!#4A/1!#4A,}i3=3WMc!sS$=!sSBDi3>3MU!sS%>!sS'1!sS<?1E!sQ$?!sQ+1!tS;@3x2!u5$3@i3A3x25!s3$Ai3B3x!#~E$3Bi3C3x!#~X$3Ci3D3x!yR%3Di3E3x1!s3%Ei3F3x11!s3$Fi3G3x!%$O$3Gi3H2x8!s2$Hi3I2!%%d$3Ii3J2!%%~$3Ji3K2!+LN$3Ki3L2!+Lh$3Li3M2x!sn%!%&<$EOC!u4%!s+$`O7i3N3Hsp!wW$Ni3O3E!s3&O!yb$HODi3P3sfE!s;$P!zB,212Gp!{0,G!s81012G!#:`&^!#7#@8|!#7#=8~!&H6$>hQ8AQ>h!s='}!#:u%i!#:u&iQ>h!#:u'WdS>j!&J3+>iQ>cQ>dQ9<Q9=!&/p3!&C-%e!#4v&p!&#L?!#p9-!#K+4F!s%=2!s_1FQ!#KK$S>k!#H82!s$7S>!&y53S>!&x}&>!&x}$>nQ!%uf'!#K'/!&xx,!%uY2!t^-!+Ij'>oO1S>!%sx'S>qQ!%uR$>q!t6%rO2S>s!#K+%!v^&>S!v^8!#I\2nO2S>t!#I\18eO2Q>t!#I\3!&w:A!tQ$!#I\$u!#I\/nO1Q>uO!&\a@!&8+79>!&8+$>vQ9bQ!&Am+!&/H&!%nr0!&#+49!#IC%8e!%tb+>rO3O3Q>SQ:kQ8dQ>R!vj$rQ>YO5!#Hy%g!vS$!,>V$+01Jp+01Ip!%[/'!%[?+Dp+01Cp+01Bp!%Zf'Q2Nf}f|f{fzfyfw!}WK!#9g9!sJ%6!sj&F!sj-F!s+4!sp%F!wz&7s!~I&!&r|98:!~I1!&rb/8;!sc%!&rR48<!s]/0Q8>Q!&r%,8@!tC&!&ql&8G!#3:%w!s7'F!#34%x!#34&xQ>!$5P&>j!&nD+>xQ6gQ6hQ8KQ6B!&nH$O2Q<}Q=1Q=2Q=4Q=5Q=6Q=7Q=8Q=9Q=:Q=0!t~$EQ1WQ<PQ<RQ<UQ<VQ<WQ<XQ<YQ<ZQ<`Q<aQ<bQ<c!%97<!'q#$2XFS>y!$?J2!$v%$<3O2S>zO3S>{!$?u,!$@>%!$w'+Y2S>|!s1&[S>}!to$DO2!sQ$S>~!$v~/<5O2S?0!s:14O2S?1Q5nO3!$@f'O2!$AB%!tm+!tT0o!tT0Q!t4+!t%+?1!sK&!sv-!$A`A!s+&!#De$f3Q;NO4f3!$Ar0!sI2!$xw'!sM-!}|%!#EKw69!$2z%8DO2S?2!$@%I5x!$?%A!'Xa$nO2S?3Q69Q!t$+!$]X$!$B-A!s=9!$AF:!tW??2!#G~/O6!%cmI!$jL07<O2O3!$CN'g02ZDS?4!t/&!uc&f!sJ$?3!%d#/!$Dg^!w^%5O2!v_$!$}ub!'[gp!sq:}Q:vO7S?5Q!'['+!ybC!$F7@R!%TCNp!$;2+6CO2S?6!z4-!s$%!$}o_B!%]j@!s%$=!$}w%6Bf2!$TA/Q<~!$F/+!#Vc$1Bf2!ys$!$Uc'f4!%d%%!$Ow%!#7n$f3O2!%H^4!$<h'!$G7$Bf3!$<f&:O!%@?%!sI&!%H-%f4O2Q35f4!$Rg/!s+8!%#,C!s+$!%_@+;9!%GV+!tb%7O2f8f7Q2Df<f=f>fPO<!w1$5i3Q6!$C4$pB213Qi3R!s6%5!s6$Ri3S!s6%6!s6$Si3T!s6%7!s6$Ti3U!s6%8!s6$Ui3V!s6%9!s6$Vi3W1r!s1$Wi3X1q!s1$X!tJ$!+p}$!$Fd/!s+$D!vG1!'^z$35Q2D!y_&7O2!$=T$g02ZgQ7yg02[oQ!+o4$4`O1S?8Q3<Q?8Q1dQ>kO1S?9Q3>Q?8Q?9O2O3S?:O2Q5DO2S?;O2S?!'P?+!&B#5F!#Hf6!s/%i!#Go2!#Fg'?=O2S?>!#?Q%6S??!&CK2?;!':o$2Q??Q!&Bf$?>!#vj-?;!$@r$Q7y!yX%S?@g02\OS?AQ7xQ?;!&Bv,?@Q?>!'Q-+?<!s5&!&wU%yQ3KQ3OQ19g02]bQ3OQ?8Q3;Q?!t`$!&eb&5O3O3S?Bg02^JQ7yQ?:!t2/BQ?>!'QAD!s+583Q!&v4%Q8P!&w&2N!'Xw,?!'Xw38kQ8S!#Go$?DQ8!+X6&8MQ7?!&{f%!#]L:8u!&9y;jO!$9R58Q!&|F+!&}x&!%},%!%'c%S?E!#]A%7y!#I3-E!#OI>!yX/!#OU0!#Nm-S?F!yZ5G!#NS%?G!zt%Hg02_R!#zm&!'H4,!sc$2O3!wv$S?I!$&j5!vy/!vh2!$<@$?>O2S?J!vs0!uf+!#zm77_O1S?!#u8+2S?L!v58!#Nx1?HO2S?M!#Nx17yO2Q?M!#Nx2?H!#Nx@!uc$O4O2S?N!#Nx-!s^$?NO!$;]U80!&|z&!xw$!zm1Q!zm/O!zm4u!{H$!zm$PQ!&|_'8RQ4K!&|_'!zm:q!zm<M!zm8k!zm,!+d\,7Z!x0+S?Q!x,&!w^1F!#|R5!~:$!'Qm%g02`>S?RQ1V!#6d$`_S?SO2S?Tg02a>S?U!~X%O1Q1YQ1:Q?S!&Je<!,yy0?VO2S?WQ<7O4S?XQ1OQ?TO1S?Yg02bCS?Z!#3[%1dQ8BO1S?[!#yO9!s%8!#Xk09~O1S?!#yu%S?]!|n1!s$3S?^Q?VQ<7Q4b!%pj$!#u_$4bO2S?_Q32!$Ulw!#AZ$?[O2S?`!#Ak+!vG%a!#BKHy!sX$a!'xJ'!s7&`!sr'^!#3F$bO!$V@I?[!tN$Q!%#\$?V!%vF$1B!s?$^O2S?c!$VS-O:g02cOQ?TQ!y1,O2S?dO6g02d0S?e!sC1Q1L!s7$XQ?YO3!#9F@!|t/!|c2?J!|c0!{VC!$+=<!yT2!s/52!sY4!sD-63!y^1f!s3/!,t,3S?h!s95i!#89&i!wq%jg02dQS?kg02e=S?lQ31!#8G6h!#8G$S?m!sD7g!$+\,;!s8$fO1S?n!sI$;Q?n!sb%oO5S?p!#9'6!wA=!#9'$1yO2S?q!wL9!#B#4!#8{0r!#4C9S?s!#8~0jO2S?!#`x2?LO2Q?!#`x3?j!#8~Ap!#8~'!#`x/!s^$?uO3dg02eiS?vQ1!%R2'!to%!#B&$?>!&y8+?o!#Ag$wQ<7Q2aQ1<O1S?xg02g9S?y!#BM$gbS?z!s1%h@S?{f0O1O4S?|i3Y2bspB013YS?}Q1yQ!#:C$1Vg02i@S?~Q1=O2S@0Q1YQ!s4$g02iiS@1g02jRS@2!xX$:Q?mf!+}T0!':%-8rQ!'9H-?J!'9H/8wO4O5!ww$!uW&LQ5WO3!wc'O5S@3p+01GO!&LF&E!#<8%?sO2S@4g02kBS@5!%8J$1!,t,%Q<?Q1yQ?wf!&MF$;Q1MO!$TA$MQ1zO!%M#$lRS@6Q?wQ?VQ1BQ1kQ<2Q<?O1O!&l7&?!'_{'!'q?&!#GM$E!}l07;!|\-@7!$?\0?=Q!s9%g02m`S@8!x3$;!x,$Q5:!sF+6S@9!#8C%?VO2O!#5/$njS@:Q@4O1O;g0302S@;!#4y/9!tr$:g031BS@<Q@3O1i3Z1v!xI$Zg031jS@=!#54%?wQ?WQ<7Q@9f0O6!xa$Q!sP%S@>!&9x&g0334S@?p!%nj'O2S@@!xO$!#Kn/2EO2S@A!#K/&!#Jh%@!'{|%!s1$Q@A!#J8+@@!s5'!'%H'!t,%3S@Bg034:S@C!tD/!#Iu'@BQ@A!#IuD!z8?q!z8&S@D!z;,!#7X$!~k0G!#7XA!#7I1!#7s3!#>%4S@E!s95F!#6s%@FO!uv$Gg035BS@H!$L'/2!sR$I!#6U+!sq$2!'4V41d!tG%2O3Q:!u\$J!$avG8!%R^$!w|%S@!+tR$Q!'ED,8nO4Q3hQ!vT4!#BS:7^O1S@LO1S@M!ug+2S@N!w'8!#Hm1@GO2S@O!#6m2rO2Q@O!#6m2@G!#6m@!uy$O4O2S@P!#6m-!s^$@P!#HmWj!+wn&Q8v!#Hm2u!$Ox'@QO!'NP4t!vu$kO4Q9D!s:'Q!zV$R!zV%R!#Hm:9@!#Hm;!'<X$@S!#Hp3q!&v='@T!{o,!#Hs%!#7%%S@U!x;&!wd1H!#Hs5!}8$!'sb&?R!#B12!#HY'y!#H,$@VQ?YQ!#Gx'?[Q?^Q1x!#F`-!#FU|!#FJ-1xO2S@W!#FJM@W!#FJ'!#F4O1x!#F4'1x!#F4$!#F%2Q?dO6Q!#Eg9!vQ$!#EgB!zQ8@!zQ5!z@'@RO4S@XQ2WQ!x[C!#ExB2!#5F0!+}O-@!$Hd3S@Z!#57&!&s0$@[Q?kQ!#Dz-!'wl-!sg$!sM$\!#Dz23W!s?%]Q9WO5S@^!#5-/!uQ%!s2&!{l-!{[2!$l#%7O2S@_!{f+!#DZ;!#4h0`!|&:S@!&sW0@[O2S@!&sW2@NO2Q@!&sW3@[!#4kA^!#4k'!&sW/!s^$@cO3dQ!#DU3H!#A|%1y!$Xk$@dQ<7Q?}Q27!u~$FQ!#CT,Q@1Q!#CJ'@\!#CJ1!y~6M!y~,s!#5Q2q!#5Q+eO4S@f!$#{3@!z\$kO4S@gQ9>!s_'kQ?q!#4t%O4S@h!#5W9K!#5W;Q!s_%i!#5W3t!#5W+j!#6p+!#5W%R!xo'!#ET/@N!#ET3kp+01I!#ET3@aO2S@lQ!#EO'H!%bU$Q5kQ27Q@dfU!#EO428O2O2Q@6Q@dQ1x!#3/%<2!+ly%!#EJ%@d!#EJ21y!';/'!sA-x!s9'@8Q1y!$]d-!sA'6S@mg035nQ1xQ5k!%&]$5O:Q@:Q@lO1O;Q!#D|3@d!tR$<Q@k!&o9$3ZQ!#Dm'@d!#8-$Q@mf0O6Q!#Da/75S@!,U@$!u,$1!-R8$@oQ3<Q@oQ6FQ3>!s/%!~-%pO2S@qO2S@r!w|$!#E0/6GO2S@s!#E02s!#E0+sQ@s!#E0+!s\&EQ2CQ@q!v5%!sE-@r!s5'Ig038<S@t!tx$g038hQ@o!up$pO3S@uO3S@vg039SS@w!uE%@p!#E`-vQ@s!#E`>!{&/!zU/!zD2@_!zD+S@x!#7@&!#3q/I!#E`D!s//!#V142Q1sO1S@y!#7D4z!s95{!#7W&{!wg%|g03:\S@}Q@t!#U75!si$!#E`8!t?$2O3Q@pO4S@~!#E`5!#3$-!~o2!#Ef%sO2SA0!#@p&A1!#AS$@xO4SA2!#g?<@LO1SA!#Xc+2SA4!vs8!#EP2|O2SA5!#7c2`O2QA5!#7c3|!#7cA~!#7c&A6!#7c/|O1QA6!#EPWR!#6}'9D!#6}2t!#6}'A7!#EP49KQ8s!#6z$A8Q!'ZO'8uQ4K!#6?%!#EP;C!#6w;!su$9!#gB49@!'93+!xD'!{V&!x9&:O4SA;!{Y&!wd1J!#EP6vQ@s!+:49!xx&!xQ:!|FF!#O$3>!'3%1SA<!|94A=!|9&A!,g}$A>!$ks/!#Nn-!sd$!|4,!sA/>o!sA'?O4SA?!#NnH!#pA&!#5H%KO2SA@O2SAA!#=23@e!xz%!|J/!#A#9!|?1B!|?GA>O2SAC!|?2A4O2QAC!|?3A>!|?A!ut$!|?%D!|?/!s^$AD!|?Z4!|?5!|-1!{u2A0!#?6&AE!vQ%!ze,B!zeC!$tF$@AQ3LO3SAFQA@!#=h%AF!#=h2@A!#\4%!+s@$2QA@Q4r!sc$!,kB$Q5:!+u$/!$tH'9Q1:Q@nQA@Q@qO2SAG!uh$!#<'0LO2SAH!#<''!$?h$6KQ!%vJ%!#;u+f0!#<}$2Q!sU+8!#<Z%AHO2!t|&!yv%IQ5eQ6KQ5fQ6K!$-u1!$-x,LQ2`Q=H!$:r+SAJ!&t#d!$2;F!&1c+wO!&4+t!$5Op!,+$h2sO3SAK!+jU5!+j:9!tBW!'-c-AK!#S\&!&:&'A!{T$!%J'HAM!'-CX!+kUA!s+$B!zQ=!$4j/!&Ut%!&WL9Q6;!sV'BQ1!%VV%!+kI:!%Ky+!+kv&3O2SAN!v</!%L:%AO!'/d@!+k{Gf0Q6Z!&VQ/?7!+{{&fIO:!#Vd%!#df-!#G>'AI!~H/e!sE6!#G]%!sE/AG!s5'IQ@tQA@Q@uO3SAPQ@w!s4$!#G?-APQAH!$0pWRQ!#:[&!#7O5AEO4SAQ!#73F!#>,B!#Wp4!#>B-!-u]$A!,w|4A!'N/3SAT!#>?&T!#>?$UQ!#GM-1dQ16O1SAV!#>G,S!#>G;AR!#GU-AW!#>G/!uq%!v`<!,_u&AHO2!$iV/SAXQ3vQ!#C$&A:!#X=;!v2-7]O1SAYO1SAZO1SA!'i1-A\!#;H9!#>T0UO2SA!'sv2ABO2QA!'sv3AU!#>TAW!#>T'!'sv/!s^$A!'svXN!z',>!z'+9AO4SA_!#>W+9EQ!'|j-A0!'lb%O4SA`!wW94p!wA,aQ3vQ9I!#GC-9LQ!'{q-@_!#?Q'b!w`+A!'wy:!#?K'!|s$!#G2'!#>K$?Q27!#ME%cQ!#>K31BQ26!#SV$AdO2SAe!$=n'Af!$=n22!'3d%!su&gO2O2SAhQ!sP+AeQAf!#>`&e!#T<'AeQAeO3eQAhQ?AQ6GQ26!~y$!#A-127O2SAiQ!t$'jQ5:Q26!s6%!#3O'j!ss&!s5&c!s5'!%7_$!ub$3SAkQ@C!up'!sb,kQAe!#43>!x+5!|6%!ws'AbO4SAl!wWA!#rxE2!sA1!s%+uO1SAm!#3W4!'uf4A!'uf&A!'uf$ApQ!#r{-!#T9-A!'uV0!#e/-!t:$2O3Q@]O4SAq!#K'5!{^>!#3b%eO2SAr!{i+Q2WQ!vA+!#Jj5!#3</s!{9:!#3<0pO2SA!$&D2A\O2QA!$&D3A!'uGAA!+\R'A!$&D/!s^$Au!#3<WQ!#3<+M!#3<+`O4SAv!v\,!$d]$!sY&tQ4K!'uc/!z36eO4SAw!#3',!'~q0@_!#3},!#N{&!vp1!'eX6!{k$!#3'6AHO2SAyQ!#3':LO2SAzO2SA{!#3'+|!#3';!su%}!~%%~Q!sP+A{QA|!#3'&{!#3'+{QA{O3eQA~Q?AQ6L!#3'3AiQ!su&B0!~x'}!~<-B0!sh&!sw&y!s5'!~x'AHO3SB1!~x&AH!sb/1QA{!#@,D!x=>Ar!'Zy+B2!{k$!wZB!#3-B!#?e-!#@-6!$,/&SB!#TM%SB4O1SB!,&z'SB6O!#3>2B7!#3>%B7O2O3SB8!#3>/!~{/!sd$!#3>8!t@$!sA,!#@X'A!+PN$B9O4SB!,&}0!v2%!ve&!{;=!#3Z%{O2SB;!{F+!#@&<FQAZO1SB!#Y}+2SB=!{j:!#3\/B8O2SB>!#3\2sO2QB>!#3\2B8!#3\@B!,&b'B?!#3\-!s^$B?!#3\Wk!#3\+!'d&6!+NZ:9dQ9M!$#0$!'cr+@!z^$!-%]&B@!#3x8:iO4SBA!#`B3H!#p;'BB!'cV/!#4r,!wi&!wB1!'cS6!|y$!#4-/g03;HSBCQAe!,%R%3!$=l&!xW+!/:F'BDO1SBE!z/$;QB!,l6$BFO2SBGO2SBHQ!#4n2g03<OSBIQAd!sy0!-GT,BJ!#3^$K!#Xd1AdQ!#Xd1BIf0Q!sU'LQ!sX+!#Xg&BK!#Xg+eO2SBMQ5eQAdQ5fQAd!#Q<4!#Q?&!'CI~!'CIv!$fNp!$eGB!,Ye/1Q2O!'D?-BN!#Wy3!#W{m!#Wx$26O2SBO!,[r$BP!#WvGBP!#Wv1SBQ!'EyaB!'0l+SBR!yd=!'F67!#Ws+Q1?Q6<!'`?%IO2SBSO2SBTf7!#Wg-!#Wi126f1O2SBU!#WZ$BU!'jB&BV!#WW3!'/KGSBWf0Q6Y!'/356GfLO9!#WX;BIQBM!}<&!}9$e!sE6!-Q|$!~s%X!sP4BH!s5'Ig03<mSBYQAe!$F~+BFO3SBZO3SB[g03=YSB\!sG$;!sA$!#>w+[QBK!#>w>!#6j-!#6Y-!#6H1B;!+2N&B]!#6KB!#WpT!#?--!s/'B!#5U%SB^!s,%_O!#>k3`!s95a!#>~&a!#6x$bQ3UQBY!#>H21dQ!sd$!#xQ,!#KY,!t:$2O3QBFO4SBc!#>h0@!#WzGBK!#Wz2Bd!#:c&Q3{Q!vf-!#KL4!#>n0e!#:R9!#>n0bO2SBf!#>n1B=O2QBf!#>n3b!#>nAc!#>n'g!#>n/bO1QBg!#>nWu!#>n+b!#>n2H!$`j,Bh!#>q2:hQ9F!#>q$!'eM'9KQAr!'zq$Bi!s^%j!#>t3a!#xF29@O4SBkO!#xF4d!#xF'!#?|'!{]&!'|p$Bl!{],!wV0N!#?&6[QBK!#L20BCQA{!~M&mQ!#>B2QBIQAz!#=O'n!#=~2z!#=~+BLQ!sF+!#=l'n!#=l+{O2SBoQ5eQAzQ5fQAz!#7-7!#=o~!#=o~!#=oV!'KZ<!#<lVAL!$||0!#=v$v!#=v0!#=x,!#<Dn!s+$NSBp!xB@!#<MA!#mB$!#m?%!#l[$f0O2QBS!#m:2!#:5$!#<-Y!s+$NSBqf0Q6X!'DD86LfM!#li=BIQBo!#<7'n!#<76oQ!#<+&!sE-Bm!s5'IQBY!}/$ZO3SBrQB\QA{!#;l4rQBn!#;l?!#3b3!#7s$!#3Q&BlO4SBs!#3#@!#;^BF!#;^9!#8`$!#;L%!&#t4B!-C~4Bv!#;L&v!#;L$w!#;L/1dQ1ZO1SBx!#;9,u!#ST<t!#;T/y!#_l5!#7Z4!s+&!#;T'n!#;T&!#7p,!#7_$Q2WQ!vY+!#SI5!#SL$YO1SBzO1SB{O!#;a,|!#719!#;a0wO2SB}!#;a2eO2QB}!#;a3w!#;aAy!#;a'~!#;a/wO1QB~!#;aWq!#;a'!'|'7!#;a'C0!w,34pQ9b!#ST%!'{h'CQAr!#;1$C1O!#`N5!zz%!sg&|!'{4&SC2!#;^4:h!#;^'!'{8-B;!'{8%SC3!#;^+!wS0O!#;^6rQBn!#;^-WQ2HQAzQ8=QAz!'i&%6FO2SC4O2O2SC5!sJ$!%_L?!v35!s+&]Q4T!vt$SC6!vD/!v39!sa2!$3n-!#TJ$2HQ6DQC4O2SC7O2SC!$FO$!#Ci-Q3vQ!vd'!v7H!'|3-!v&%d!v&$dQ!uw'9!uw`!u</C5!t~+SC:!v/KC6!uScg03>bSC;!$JJ%N!&_|%!&fy&2CfNg03?oSC<!-#d1!&ga&1Q;?Q!'sa3!#@Y~!#@Y~!#@Yy!'e5<!#U\@O!#@\0;P!#@W2O!+$dJ!'bl'2!s%I!#OV,?!%y`3!s$7SC=!'>t%!&_='!#B8q!s+$OSC>!z&C!#BAFf8!#WG&6f0O2SC?f9!#B<2O2Q35QC=!'}2D!#BE@!s+$OSC@f0Q6W!'_lA!'_Z&!,tk%!s+$KO3!uX1!&ih0!%Q;+oO3Q5p!&i]3SCA!}0~!}0>!#`&B!%L$-SCB!+&Z4CB!+&Zo3!'E;$2;O3SCC!+&`+!&ee%!s>%D!xZA!'|T$;KQ1?Q<L!'zx%HI2Q;DO2SCEO2SCFO2SCGQ;GQ;FQ;Hp,2R2!+'4&SCH!zp3!we~!we@!#5o<CB!'Jw'!wTc!~2%!}ZCQCCf!'bd'Q!wJC!|~%f0QCFQ;I!w-'J!w-%!&i`%SCI!~{7!#:#~!#:#w}!+-185}O!+-1~!+-1,6<!+,o/6;!#5bLf0QCEQ;K!wk+!#?F'2R2!+&[&SCJ!tR-!s%'!-Ox,!'|+[!$HjE!'w2,y!$Hj[!'xz_2s!-LV%qQ!-5n+!xa%!#nGB!'x=CsQ69!s|,!&u7W!'w[0!wn5!$FB03O2!'de$?Q6z!$F-'f2!%UL&!-I'$!sE$~!-?i$!+@/0!%TJ<!'uX/!#7&%IQCGO2SCK!$EE$!#F4+!y}&f;!z#%!'TP%!~m~!~m~!~m2!'Z`B!%[h,1dQ8CO1SCLO!%b{,!#DfP!+;W$:!#CYh!#3yJf5!+;-$CL!#Bk1f1!'8a2!#4/D<L!#4/2HI!#4/2MO<g03AKSC!&nx$!#g$$;Q?xO1SCOg03AeSCP!#M<%Og03BjSCQQ2HQ1Bg03ChSCR!$@Y$CSQ8=QCSQ4b!u,$1SCTQ<7O4Q3^Q?xg03E1SCU!+\W$SCVO3i3[1wpB013[O2Q!tP/COQ!tC+PQ!sn'CV!#h0$3[!,NBTt!#Ws';2!#Ws1:h!$+F<!#Qj7!#Ut-4bO2SCWO2SCXO2SCY!#R''ZQ:f!&c=,!v^$O2SC[!s{&9HQAr!+T@%!#UOO!#T?-!tM%\O2SC]O2SC^!#r=2C_!#YL3CO!%Oe5!+WH%~!#ZQ-!#YI$!+W;&!#S`7!/wv3!x,4R!x,0Q!#Sx'S!#Sx16KfSQ!#SsBQC>Q!#JlNT!#Jl2QCHQCIQ!#<g7!$^S,!#<g~!#;2,!#<g~!#<g@6tO3SC`!#>G1!#<jG!#7+F!t5$C`QALO3SC!%Q+HCa!'6a2!#=J~3O1f2!#=J5ANf4!#=D-!'\x%Q1!#=I%!$\7,Cb!$'[$Cb!#DU$!#=bUCKQ?7!#=T'D!#=W,@!#=W/QCMO<!#5x;TQ!#78&QCR!$Da$CcQ8=QCc!#73,d!#6C2!#6r=UQ!sU5!#6rS9d!#6r'!#5X'RO2SCe!#7#1!#5<'9F!#6:%f!#78<CZ!st,QO2SCg!#6c1TO2SCh!t%4!+fF%ArQ:}!#6q8!#6%4;!,nI@9!&NE%C!/DW,!tT'SO2SC!/Q4&!#6G$:h!#6G=U!#6GCW!wZ0!#}W%7KQC^!$=V%9WO2SCkO2SCl!sf&1;!/U_$Cm!#=k$QCm!sw,Yf0!#=6'1:Q?|O2SCnQ2Wn10112E00021013Y00!sI%f7O2SCo!$KN'Cp!$KN2C]QCk!#R#$!sB%WQC]Q!#~d$!tR9Q4S!uK&!tH:!t>+8Q39QCO!#?4$QCUf6O1O2!s8$!t'0f0!sr;SCq!su$i3\1o!{;$\!u7%f6!w6'mQ4K!tA,6Q2~QC!-^a&6O2SCrO2Q?yQ19Q?z!s+${!tY'1O4g03F0SCs!s6$6!u\,XQC^!u\$f5O6!vF&2;O2SCtQ;xQC]O1SCu!$Z:4C^O2SCv!vr&SCwQ5:!w&+6!vs<XQCw!vsBr!#z5%!sf;l!sfG!%6`$C^!%:8$CxQ@8!zL$!%4e$SCy!tr'g03G4SCz!t-,x!%:d$O5SC{!t\0!s5$QCmeO3!%Ei=!vm&SC|!%Ei/!+Qu1C]!%Er&4RSH2!%Et%!#?/$!z[%!#60$!'PO+!#B,$}O2SC~!#8~'f0QC]O!%D6&C]!sL%D0!+T7'!#@5,!+T0$SD1O!+k}&8!&8E%!tj/!t$%6^!s+$]!s+$!+hS,!%z;$;CO2SD!#:;$!+]/+QCLO2SD!#\#$?!tn+6!0>k%!+]4$6V!s+$!+\{5f0!+\q,!+[/6!s$,!u3%f0QC~g03HASD4!u7+O6SD5!u9?!u-/D!'G['6QC~O2SD!/nH%QC~!u/LQC~!u0:SD7!u35SD8!xP6HI!xP&D9O2SD:!#>P+C~!xQ$SD;Q35Q!xI$QC~!+qh$C~!sx%<O!xA36O!x8B!u}5!ur-f0O2Q!u37!w@+!u2'Q2C!u-&=O2SD>QD4Q2C!wM%?!tN\QD>!tO:SD!|-'!tJ%C4O2SDA!#Aw,B!x;$}O2SDB!#?`%!#me%DCQ8=QD!u#%O2SDD!|H+DD!%lf'!s\-QD9O2QDB!ut1SDE!w''G!w'T!z&%DBO2SD!+d^&DB!t='=!tf%G!s\$!z5-BT!s2$!z51DB!z54SDH!vQ5!u2/f0QDAg03IISDIQ2CQ6F!%RqD!$M0E!&4k$FO2SDJ!#mQ&DK!%Q{;!'go%!sV$L!%Qf&SDMO3SDNO6SDO!vtQ!vi%!vV5!w7&;QDA!#G6$DA!-}0%Q!vH=SDP!'`q,!{C%Q!'dE+4b!#nQ$DRO1SDS!s<%!sT'!&5g$4b!z?$!+ig,!sl%TO!'^q+DU!'a/,!sE%V!'dT%!s4%W!u4-T!u4&T!zy&!sj'X!'aB,!s\%YQ6B!tq&2SDZ!v%$!s7$!sj$35QDTQ!'aM/D[!'aM,!sj%\QDR!uc&C}Q!'aM,D]!'aM,!sR%^!sR,DT!#7'&!sV+_QC}!sA%!}h$e!#34+`Q!vY'Q!0gL$!vU%D=!vU$!sN,a!su/bQ<m!sA,cQ!vB0a!vB&a!vB2dQ<q!s[,eQ!v30a!v3&a!v32fQ<u!s[,g!u[-!'dV/DhQ<x!sN,i!sN-aQ2C!sN,jQD=!s=&!v#$!#8A0kQ!y^/!'o>$!v/'9!y^+!sV,l!v3/mQ!'o/+!sE%n!v71l!v7&l!v72oQ!'o#+!s_%p!v;1l!v;&l!v;2qQ!'no+!s_%r!uo-9!v?0sQ!'nj+!sR%t!sR-l!sA&!sV,uQD9!sA%!yH&!#7e$8O2SDv!sh&w!yR,!sD%9O2SDx!vS,<jQD!%^Q$!yd%!s3+!t6,yQ<m!s>'SDz!vP08=!s~&:O2SD{!sJ&|!ve&|!ve2}Q<qQ!sL+~!va0!sp+;O2SE!#@o$SE1!vv%E1!vv1E2Q<uQ!sL+3!vF,<j!sm&<O2SE4!sG$!w+/E5Q<xQ!s?&SE6!s`,!tO+=O2SE7!s`%E7!s`,8Q<jQ!s?&SE9!sZ0>!~D'E:!wS0F!%4R&!wM2GO2SE;!wM0E;!wM-!s3+!tM'Q<m!s;'!wG9HO2SE<!tS&=!wG%E=!wG0Q<qQ!sI&!wA9IO2SE>!sj&?!wA&?!wA0!w>$!sI%!w;6JO2SE@!w;3!w8$@!sZ2!tC+KO2SEA!w5&A!sZ,jQ!s<'!sT/!#6M&!w+&!+|b3EB!#6+,!sC-!w0/!s[5CO2Q;!'w;-EDQ<m!sO6E!wC0;E!w-%;E!w-0SEFQ<q!sd6G!w=0;!'wB%;!'wB1EHQ<u!sd6I!v[,EC!{:0JQ<x!sW6K!sW,;E!sF/!s`,LQEC!sF&1WQ=<Q=>Q=?Q=@Q=AQ=BQ=CQ=DQ=EQ=FQ==!sP$H!wA$fQ<lQ<nQ<pQ<rQ<tQ<vQ<wQ<yQ<zQ<k!sP$J!wk&!#iW&EM!wb,Ad!wY0!sI+NO2QC\!wP/OQ<m!sF,P!wG0C\!#`J%\!wG2QQ<q!s[,R!w>0!s[$35QC\!w>2SQ<u!s[,T!w5-N!w50UQ<x!sN,V!#>A,\QAd!sN,!s_$!s=%!v#&!#n#%EX!v#-z!v#1!sI'YO2QCW!v#/Z!v#$!sF'[!v#1W!v#&W!v#2\!v#$!s[']!v#1W!v#&W!v#2^!v#$!s['_!v#-Y!v#0`!v#$!sN'a!v#-WQAz!sN,bQEY!s=&1W!&c4N!&c$-!&c@-[Q<\Q<]Q<^!&c@=!s%JQ!#h$/!s%A!&b<0!&bi%<O2SEc!&d?99O2SEdO!+[X&>z!&d<%!&bh/|!s+$}Q!&>U&Ee!&d7$Ef!s|:=O2SEgO!+\V0<;O2!s71:O2SEh!&cm+!sm+?1O3SEiO!15p'!&dn9E!$<Q1!+^+'5O1O2SEjQ!uR-!tC&6O2SEk!u/3?0!sN,!+$Y-o!tR,O3!tG$pQ!&h+;?O2SEl!so+!uQ+EdQ>{!si-!t5%p!sD'c!&gM%!t,&!w>+!v}+5n!t0'@O2SEm!v0-!s$'!&g0J!&fk/7!,/-%!wN$nO4f4!&g@,2!sY88!sY&!yk$oO4f5!sG2>!sG&>O2SEp!#hW$f!&hc>!sW';O2SEqO4f>!sG'!s=$9O2f>!&hX-!&hq+!sm8!z9$rO4f6!&i5g!&fqW6!&fq1SEs!$+=I!&fG$5O2SEt!+'<+!&fg%6!sF&8YO2O3!s3&3XO2SEu!&frN!u`m5~!u`4v!u`IBP!uU35~!uu'!$_^$Ew!s6&9qO2SEx!uXe!#XLB69Q5~!#XA&Ey!%#Me!/Go,!sS?6t!tJ0O7O8SEz!u\Z!wHK!wB%BO!%[R$E{!wV=rO2SE|O3Q6t!wKe!vvE!'8[9@O6!|KHgO2SE}!x;2~!u$_!voJ!}h55~Q5{O3SF0QE}!vY~!vY+!#`nF!|b%~O2SF1!v>'F2!w<;AO6!vY~!vY'!x%&eO2SF3!zG7sO3SF4QF1!vdO!yuPBO6SF5!s[RCO6SF!,@PRDO6SF7!s[REO6SF8!s[RFO6SF9!s[RGO6SF:!s[RHO6SF;!s[RIO6SF<!{2XBPQ2qQE!0e4+!tGPJO6SF=!s[RKO6SF>!s[RLO6SF?!s[RMO6SF@!v6XEx!'HT1!tGPNO6SFA!s[ROO6SFB!t|X!~D%F!#@Y&1GO2SFCO3SFD!xM$!#<+&SFE!tcRPO6SFF!vJBu!$]v0FG!$HN-!s$;!#3|Y!tX@!$<`$FC!tX+H!uN;QO6SFI!$;Da!|K%!+~|$E!/^>$SFJ!#@8G!wx&J!&eJ1BP!,jp/BO!$S9$BPO!,K#-SFK!'%;&!s$/!$<'Ri3]4__x!'Ib$]i3^4__x!'I}$^i3_4__x7!s4$_i3`4__!'I2%`i3a4__x9!s4$ai3b5__!'I[&bi3c!s5$!&9p$ci3d!s5$!tS$3di3e!s5$!$9Z$ei3f!s5$!'J#$fpB!$jGV!s+$Pi3g5__p!tF&gi3h!s5$!tF%hi3i!s5$!tF%ii3j!s5$!tF%ji3k!s5$!v$%ki3l!s5$!v%%li3m!s5$!v&%mi3n!s5$!v'%n!#W/U!#W2P<g!',B'SFL!#Yn$f7!#\:%6Cf>!%/V%!#d~&DR!sV-M!#h[/2O2SFN!#\u'!sa$:!sa/!#\W+f5!',_$5!#\U0FOQ!sz25O2SFP!sz,!/zO&!sz0fCQ6Bf?!sr0!so+f<!sd,9O2SFQf@!tc:@O2fF!sg:FQfA!s]-1?fHQ1?fIQ1?fJQ1?fKQ1?fLQ1?fMQ1?fNQ1?fO!t&&DvQDxO2Q1?fPQ1?fQQ1?fRQ1?f!,f~$!t5$@Q2!,<e$fTQ1?fU!sb&1Bf<f=O2f>!sg%V!sU&?!sU$O2!s$E!so'!$E~%>O2fX!s<+D{Q2HQE0f<O2SFR!$&}'FR!vm$Q1B!sI'7QD{!sy'!u|%!s+\!$FK;3]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$fpB!$sQV!s+$P!sh$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$nf0Q?7!wK&U!wK$SFSQ;F!s9&\!s9&TQ!0#0+;fy!{V%y!$%B&6VQ!/~+%6!{P%p!/37$O2QD3Q6xQD2!%8S0Bf!&V0%!sv%qO2fOfdfkfqfxfcfN!#x@&!%~l$rfjfy!sy$fTfifofpfvfwf}f~p!-%F&`OZ!$+3$i3o!+R2$5!'5}$oi3p!s7&!'5~$pi3q!s7&!'6#$qi3!+T_%5!'6$$ri3!+T_%5!'6%$si3!+T_%5!'6&$ti3!+T_%60!s7$ui3!+T_%61!s7$vi3w2r!sT%wi3x2q!s2%xi3y3H53!s3$yi3z3H52!s3$zi3{3H5!se%{i3|3H5!t'%|i3}3H4!sg%}i3~2r!tf%~i402q!s2$40i413H4!s3%1i423H4!uE$42i433H4!uc$43i443H4!v%$44i453H4!vG$45i462r!sY%6i472q!s2%7i483H4!u$$48i493H!+V,$49i4:3H!+VK$4:i4;3H!+Vi$4;i4<3H!+W/$4<i4=2r!tM%=i4>2q!s2%>i4?3H!+We$4?i4@3H!+X'$4@i4A3H!+XI$4Ai4B3H!+Xg$4Bi4C3H!#=N$4Ci4D2r!s?%Di4E2q!s2%Ei4F3H!+Yc$4Fi4G3H!+Z%$4Gi4H3H3!u$%Hi4I3H3!u$%Ii4J3H2!u$%Ji4K2r!t3%Ki4L2q!s2%Li4M3H2!u$%Mi4N3H2!u$%Ni4O3H2!u$%Oi4P3H!$YN$4Pi4Q3H2!sg%Qi4R2r!tg%Ri4S2q!s2%Si4T3H2!s3%Ti4U3H2!u$%Ui4V3H!#@'$4Vi4W3H!#@>$4Wi4X3H1!u$%Xi4Y2r!sY%Yi4Z2q!s2%Zi4[3H1!u$%[pB212b!s+$c!s+$d!s+$ei4\2r!t1%\i4]2q!s2%]!sD$!10K$g!s+$!1->$i!s+$ji4^2r!tZ%^i4_2q!s2%_!sD$k!s+$l!s+$m!s+$n!s+$opB213W!s+$!'?BA!s+$KQ6GQDNO6Q1?Q!$?h3QD:!$?i&FUO2O2!-;W$K!#xE/!$Bz$!#x1$6!sF0!$EG$!$CB/!sF%!&c@AC|!&c@W!$Rz+M!$Sv%!$UX2WO2SFV!$UX:C!/P$%FW!$UXHVO2SFX!$UX1YO2SFY!t%3;!$eo%FZQArQC!/mb&F[!$U^D!sj+:f!sj&\O4SF]!$Ur=!t[+P!$g7&F^!$U|4XO2SF!'}H,B;QC!%AK$F`!$V#9Z!%HGA!s%$B!/x91SF!%\0&F!%\0$Fb!&f92!%\3/!/ww%SFcQB9!&e{$Fd!%GH/!vU5!uw7f8O!%?24!vV'!uY-!%[r5!%G7-Fe!ux8O7SFf!%G:/FbO2SF!/C>2B|O2QF!/C>3F!%[uA!uh$O4O2SF!/C>/!s^$FhO!&f,6Z!$R9'f8!xB$!&ev<Fc!&evCCf!|N+F_!|A2F^!|0@FV!{{2ZO2SF!/Cp3:!/Me%FjQArQF!'{G%!{xEFZO!$^X>Cg!s}&!'>S+!}G+!{M&!/o%'!&f,/B|!&f,2Flp+01[!&f,3FfO2SFmf1Q@:QFm!&d%8CxQ!&d%$Fl!&d%4Cx!$VF$!&O9%Cx!%E%&tO2SFnQC^!s@31BQCv!$%i%QFnQCy!$Z/%!&er$Q!0gE'5<QCtQC]QCuO6O6!&e01Q7KQCYQCkO2SFo!vQ$!$Z$9[!$`1&!$_~@!zb$pO!$_~&Fq!$_~3X!$_~&!sB&WQCXQ!$_~=[!$_~C!t>+!$_~33!$_~0Cq!sR+!$_V'3!uk,4K!sq,!$_V03O2SF!$_V8!%z6$4QCs!s1$!$_Q,ZQCY!$_Q$2!$_Q%X!wd$SFsQ;xQCXO1SFt!$_Q5YO2SFu!$_Q&Fv!xH$X!$_QBZQFv!vFB!$_Q?ZQFo!sfG!$_Q%Y!$_Q$FwQ@8QCY!$_Q'Fx!tr+!$_L'ZQFw!$_L'Fy!tW0!s5$!$_LD!vh%SFz!$_L?X!$_LB!$_21X!$_2+X!$-u$F{Q!$^p/D5Q!$Z_'!$ZE2XO2SF|Q35QF{Q!$Z3/D?Q!$W_-6KQC4O2QDEQDOQDPQDQQDUQDVQDXQDYQD[QD\QD]QD^Q!$M[46K!#N{$!$6m'6KQ!$6m-!sF&SF!$Q:$!s6,~!$BY0!sn+!$6r,F~!$6r$F~!#XO0<q!sU,!$6l,!sU$35QF~!$B/3!sU+!$6>&F}!$Au1!sH5~Q6K!sH+F}!s:&1WQDkQDmQDnQDoQDpQDqQDrQDsQDtQ!$JQ1DwQDyQDzQD}QD~QE2QE3QE5QE6QE8Q!$F`$!$FN$D`QDbQDcQDdQDeQDfQDgQDhQDiQ!$Nn3!#\/%M!$Fx9NO2SG0!wK0G!$I>$!wH%!s3+!wE/!s;&!$Fx8OO2SG!$A&%G2!wZ%G2!wZ4!sI&!$Fx8PO2SG3!sj&!'ds$QG4!wo4!sI&!$Fx5QO2SG!#_<$!x%2!s<'!$Fx4RO2SG6!sD%G6!sZ,jQ!s<'!sT/S!$Fx,EBQEDQEEQEFQEGQEHQEIQEJQEKQ!$CY~!$CY%EXQEZQE[QE\QE]QE^QE_QE`QEaQ!$>%1EMQEOQEPQEQQERQESQETQEUQEVQ!$AT2!$>S~!$>S~!s%'!$<#1l!$:a2Ec!$:V'?1!$>CA6C!'{Q%!sk0EjQEm!$?0+!sV$Ee!$:X&>O2SG7!sE5!$>e,Ed!$;6&!sY%8!$>n27O2SG8!u04k!tW5!$=e,?1Q;`!$=\-O!$?:Am!uL4c!tq5!tL+G8!$>w-!t8/!$>%/El!$>}DAO2!sr+G7!t@'gQ!$A?&!,A:,!$>z&!w+,o!tr,mQ>z!uY0!s$%!$>aP!$<q,@O2f@!$>X,8QEq!$>kG9Q!$<x&!s=$En!sm/O!$>WB@Q!$?G7@!td&?O2O!$>M<@QEpO4f7!$>Cg!$=UJ!$=J=17!xK$!$=?f!$<Qe>I!$?$,1oO2SG9!tgN!$::~!vg%!$:+,Ew!$9n~!$9n,F5!tcB|!$=<3!u}~!u}$!yf-F0QE|!$9:~!$9:ME}!$#S&!$<G~!$<G'!uw&DQAL!+/&,QF4!$<D~!$<D,F2QF!$;L~!$;L1mO2SG:!}r7pO3!$;Ig!$9t<!$9Y<!$9><!$8{<!$8`<!$8E<!$7><!$6{<!$6`<!$6E<!$5><!$4{<FF!|CXG9!$7;GFI!t+Y:Q2qQF3!t+C!$6ARRO6Q!$5i~Q!$5<<SO6!s|-!$3<8O!%HEY3]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!+WS$d!s+$e!s+$fi4`5__x!$0{$4`i4a!s5$6!s5$!,nx$!$2aY!t-$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$!$1q~!$1q$!s%%!$1k'8Q!$1k'@O2f9!#RY,!$0c'!$1U-@O2f;!sK/!$13,!$1%-A!$1%7EQ6BfA!#R|0!$0@'=Q!$0@$B!$0w9!,q=$fB!se9Q!%M7$=f!'jh&!#ay$!sy%C!sy:CO2fJ!tX5>!u>,:O2fD!$1y0!$1e5!$1W6!$1G+fVQ1?f!uw$X!$1p+C!$1p'Y!#]n%>!-FS$!$1w&?!w3$A!$1w$Z!s\&B!$1wZAO2f\!s<+E4!$1T$f>O2SG;!#_4'G!$x4%1B!sI&!#UU$?O2QE!%s$'!v%%!s+h!$22w4!sP$4!+pX$!$2>~!$2>3FSQ!$1y1k!zs%k!$1y3!$1v'HO2SG<!w/&!#k#$!$2@$G<!$26<p+01G!wq%!t6%x!$29%rfxp+01@!sG$!$2A3!#eK%fyfqp!+X-&HfTfi!$2G-Ep+01Fp+01Lp!/5L&Np+01iO^pB!%]`&3t!s+$u!s+$vi4b!$1N%!$&/$bi4c!s7&!$'4$ci4d!s7&!$'j$di4e!s7&!$+0$ei4f!s7&!$+N$fi4g3r!,b9$4gi4h3q!s3&hi4i3H!$3<$4ii4j3H!$3Z$4ji4k3H!$3x$4ki4l3H!$4>$4li4m3H!$4\$4m!u+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~!s\$!tK%!$'{$!u]%!uR%!$27%!s+$!tH%!t[%!tn%!$,P$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!$/A;!sD$\!s+$!$/5A!sJ$!y^$!$/%tLQDIQ6KQ6FQDMO3!$/4$!#lW'!$-y~!$-y2Fz!$-yWCi!#}C+Y!#}C2!,Gk,SG=!#}F6_!#}F1[O2SG!'S3&FWQArQFZO4SG?O!%l]If:!$,Q&G!'s3;Fj!#}^@!/{&%GA!#}^+!+Dz,B;!#~q'SGB!$'R%!$'30\!$-,F1!&ON4!&;A,SG!0Y>4G!,OY$OQG!/u@$GE!$-N2!&O,-!sg$!sM$F!sD3BxO2!,@p$5SGG!&O'5!wt5!w+2!,]k'!x1'G>Q!wk,!v5+!&O&5FQBzO1SGH!$-i,GI!v\8O7SGJ!$-i/GEO2SGK!$-i1FeO2QGK!$-i2GE!$-i@!up$O4O2SGL!$-i-!s^$GL!$-i7\!#yV'f5Q!$-i@GF!$-iCF\!|L,!+E{2GA!|L/M!|L7Y!|L2\O2SGN!t&'^!|L$jO4SGO!|LL;!$4%5!sI%!|I&WO4SGP!|L?!1^`%G!+NH+G!'^=,B;!$/m%SGRO4SGS!$/21Fe!$/22GTp+01]!$/23GJO2SGU!$/2$GU!$/28FwQ!$/2$GT!$/24Fw!#~+$!$-p%F!+4S&FsO2SGVQCY!s@31BQFu!$/2&GVQFx!$%h%!$/25FsQCXQFt!$/25g03J2f5f:O2SG!sV$3!&~E1K7SGX!,p,%6O!&fP%f;O2SGYO2O2SGZ!$+m-!$-u'!s[+5!s[+!t3$[!s[%\O!'43&G\QG\!&^e+GW!s5'Ig03KTSG]!tn$3SG^g03L@!t|%!&^e'G^QG\!'3LD!zv5!y>,r!#9,+kO4QGNQ!zf%SG_Q2WQGS!#3J%!~{1]!&_%D!#6e:F!sD1!'LO%SG!&sA4Ga!s95b!#6z&b!#6S$cQ@HQG]!$>G5!sd$!&^~+!#7:/!&so&B9O4SG!$>\0!un%!}YCQGZ!}Z6!}I'G!+/i$Ge!$>`9!#6u+SGfO2SGg!v{8O!&^t0GcO2SG!,iz2GIO2QG!,iz3Gc!#6uA!$>`'G!,iz/!s^$G!,izWFZ!#6F'G>!#6F2Q!&-#ECo!#7++!#6Q/]O2SG!%t@&FkQArQFW!#>;&k!&slDF^O4SGl!#6->h!#6-%m!#6-+!#7j&!#6-%j!t=%nO!$D$&!w|1^!&_E53IQG]f6f;O3QGZ!'mK9!y<&!xr:!#@J<!&i%4!}+8!s>$!287&!z1%o!|f3!s$3SGp!|v'p!|v%qQ5CQ!0er'!|v0o!|v0!,-a-!tD$!sA&!,Rf/!'Ha%SGrQ!,RH$Gr!t5%sO4SG!0@a&!v7&!0^Y0QGZ!0eh&Gu!#@h6!uf$7!&k\/SGvO2SGwQ>S!,Qy1Gx!}/HqO2SG!0@O2GgO2QG!0@O3Gq!}/B!0@O'G!0@O/!s^$GzO!,/F:!{N5!{%2!#4F$!#9w17!#9w'<O2SG{!#9w$|!#4j6!|,&!{G,!,/}0!{F59!wa6!0c:/Gg!,Rt+G!/>r$!s?+!,Rt5GxQ5XQGuQGfQGvQ>RQ!,Rt$GsQ!+Jh$GvO2Q>Y!,Ri&GuQ!1$G/!tU+|!y8&f0O!s@$!sF2!vA29!vA+>O2SG}O2O2!sg/!&+jRF^!$V84^O2!$V5:FX!sR&!#5u:G@QGj!#5g1`O!&lj&GmQArQGAO4!#E4J!uv,G[!uo&?O2SG!$ZG$H0!#ERAGQO!#Nu>F!,L|&!$V-2_O!&nm0F!'H90!,TM&!}\6!zD/a!&,B-i4n2K5pB114n!1%V+!xU:8!xU+=O2SH1!xU-SH2!,U+@!0cZ$!$H<$!v\,Y!sv&@O2SH3O2SH!&m9$H!1$V&H6!0dVC!sz%!w;$2;!s[%7!1%\-H5!tT2!&]`$!sO$8!1%\/QH4Q5eQH4g03MGQGYQH3g03NMSH9f;O1QH9f@O1O4O2SH:!tU2H4!s|+!1''%!1%e-8{!uf$!t|&f!$mP$2;O2SH<O1SH=!sY%!sV%!sS%H1!sS&B!sS->Q4!-R\'!sT&H!,8T$SH?!t=,H>O1SH!1'B$!sS&8JQH<!,7v%H?!,Th$f0!td$}Q;UO2SHA!,WS&HB!%qC+!s<$O3SHCO1g03OTp+01fp+01ep+01dp+01cp+01b!xF-~Q;W!x7%Df?p+01\p+01[p+01Yp+01Xp+01!zL$Vp+01Up+01SfRO!#_n$n!#\J+!s2%!s+/!,<I$4n!ut'!0i4$!z6<H6!vP&!yW7H!0h|$!y?6H8!s]/!y0$!x`-H!,=%%!xP+H=!s7%!s4&>!w?/!wl+3!vy$E!s7'@!x9/>j!wd-E!,He%HBQHC!,A:%f!,A:'!w=4AeQA{QA@Q!w31Q2N!w6AOD!w4M!,AI8!sJ&6!,B7&3PODi4o3sf!#dy$o!s;'!s4/i4p2P2!s}$pi4q2w!s2%q!,Qf'!,Pf$1012!$Rl%i4r1!#cn$ri4s2P1!sW$si4t2w!s2%t!sc=!s^%!#9yA!''r4C:!''\8!#8iIC9!#me$!#8T1!'0&-!$f^7!'<$-4eQC8g03Q4SHFQAdQ6FQBRQ!'HQ?N!'HQ&!+SMZDK!$%M@DJQ2qQ!,5V,!+Re>DLQ35Q6F!,2u%!&#m'HGO4O6!'=w%C7O2QHFQAz!uW$pQ!'5tBN!'5t&Q!sn%!z:,!s-C!s814o!s6;i4u2N!{H%u!t9$!,IcG!,JU9!sJ%6!tL32:!sz-!1j2%!sh::!sh,ODQ3Fg03REQ!1mp3Q!$#G$!&g$,!27PD!20p,?5O!+'Af!tb8!2,<$6;Q6B!&\z%!#zj,!#z$0!&]&>6ZQ6[!&TZ,DQ2Cf3!1~],!xz+i4v5RSTK'pB214vi4w3BL!~j%!&[z$8i4x3UD!#3E$x!,^j11!,^=2!sY$3!,^81!sL97!sLH6!sLH5!sLCi4y3MI!u;%y!#5Z6!sy40!sLH1!tmH2!tmEz3ST!tm%z!tGH4!sy=i4{3IV!x2%{i4|2IV!t#$|i4}3x3!t4%}i4~3x3!sy$4~i503x!0Ay$50i513x28!s3$1i523x2!sZ$52i533x2!sZ$53i543x1!sZ%4i553x!%=2$55i563x!%=N$56i573!$3m%57i583!$41%58i593!%?j%59i5:3!%@-%5:i5;2!%@v$5;i5<2!%AF$5<i5=2!%A`$5=i5>2!%Az$5>i5?2mc!s2$?o").
Qed.

  Lemma amemset_body :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrA.f___asan_memset) fc None m (seg_rom asegs)).
  Proof.
    pose proof (munch_refl [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL_ok as BL0. unfold BL in BL0.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2224) 2224) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2128)%Z) by lia.
    change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.
    change (?P) with (sf_hide P) in DST.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST. change (?P) with (sf_hide P) in WR2.
    carve_frame 56%nat ST0.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -2128) (bv_unsigned sp + -56) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 10 zstep.
    do 3 zstep. cbv beta. zsimp. zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
    eapply LB. eapply inv_of; eassumption.
  Qed.
End Proofs.

Lemma amemset_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (junk : list byte) (RLO2 RHI2 : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2224)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  ro_cells asegs m AddrA.a___asan_memset_1 [C8 (Z_to_bv 64 AddrA.d__ZN6__asan21replace_intrin_cachedE)] -> ro_cells asegs m AddrA.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m AddrA.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrA.f_memset)] ->
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  (bv_unsigned a2 <= 2^40)%Z ->
  (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + bv_unsigned a2 <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (amemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f___asan_memset) fc None m (seg_rom asegs)).
Proof. intros. eapply amemset_body; eassumption. Qed.

(** n = 0: no shadow check runs (the size test sends it to REAL(memset) at once), so nothing is assumed of dst but its
   place relative to the stack *)
Section Proofs0.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (junk : list byte).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2224)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis FG1 : ro_cells asegs m AddrA.a___asan_memset_1 [C8 (Z_to_bv 64 AddrA.d__ZN6__asan21replace_intrin_cachedE)].
  Hypothesis FG2 : ro_cells asegs m AddrA.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)].
  Hypothesis REAL : ro_cells asegs m AddrA.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrA.f_memset)].
  Hypothesis DST : rw_cells asegs m D [CB (Z.to_nat n) junk].
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis N0 : n = 0%Z.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RD : rng RNG D n.

  Notation POST := (amemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 lo m).

  Definition INV0 (mc : word -> option byte) : Prop :=
    rw_cells asegs mc (bv_unsigned sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk asegs mc lo (bv_unsigned sp + -2128)
    /\ stk asegs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56)
    /\ munch [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m mc
    /\ wmono asegs m mc /\ mem_inv asegs mc
    /\ ro_cells asegs mc AddrA.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrA.f_memset)].

  Definition BL0 : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ 17594333495296 <= lo /\ n = 0 /\ 0 <= D < 2^64 /\ bv_unsigned sp < 2^64)%Z.
  Lemma BL0_ok : BL0.
  Proof.
    pose proof (bv_unsigned_in_range 64 a0) as R0. pose proof (bv_unsigned_in_range 64 sp) as R1.
    unfold bv_modulus in R0, R1. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R0, R1.
    destruct ST as (L0 & _). unfold BL0, KHIGH in *. lia.
  Qed.

  Ltac acc_facts B ::= pose proof BL0_ok as B; unfold BL0 in B.

  Ltac inv_open0 H := destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & REAL1).

  Ltac prep0 IV :=
    pose proof IV as IV0; inv_open0 IV;
    pose proof BL0_ok as BB; unfold BL0 in BB;
    change (?P) with (sf_hide P) in DST; change (?P) with (sf_hide P) in SEPD;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.

  Lemma inv0_of : forall mc,
    rw_cells asegs mc (bv_unsigned sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk asegs mc lo (bv_unsigned sp + -2128) ->
    stk asegs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56) ->
    munch [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    ro_cells asegs mc AddrA.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrA.f_memset)] ->
    INV0 mc.
  Proof. intros. unfold INV0. repeat (split; [assumption|]). assumption. Qed.

  Lemma LX0 : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31,
    INV0 mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f___asan_memset + 0x90)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep0 IV.
    assert (DST1 : rw_cells asegs mc D [CB (Z.to_nat n) junk]).
    { unfold sf_hide in *. eapply rw_cells_transport; [exact DST | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
    zstep. zstep. zstep.
    unfold sf_hide in SEPD.
    apply (munch_weaken _ [(bv_unsigned sp + -2224, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z) in MU1.
    2:{ unfold sub_fp; cbn [outside]; intros; lia. }
    clear REAL1.
    call memset_spec; [exact DST1 | exact MI1 |].
    do 10 zstep.
    pose proof (stk_merge asegs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). finish.
  Qed.

  Lemma LB0 : forall mc x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31,
    INV0 mc ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrA.f___asan_memset + 0x38)) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep0 IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    - zstep. if_cases K3; zify_cond K3.
      { exfalso. clear - K3 BB. lia. }
      zstep. eapply LX0; exact IV0.
    - exfalso. clear - K2 BB. Z.div_mod_to_equations; lia.
  Qed.

  Lemma amemset0_body :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrA.f___asan_memset) fc None m (seg_rom asegs)).
  Proof.
    pose proof (munch_refl [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL0_ok as BLz. unfold BL0 in BLz.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2224) 2224) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2128)%Z) by lia.
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.
    change (?P) with (sf_hide P) in DST.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST.
    carve_frame 56%nat ST0.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -2128) (bv_unsigned sp + -56) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 10 zstep.
    do 3 zstep. cbv beta. zsimp. zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
    eapply LB0. eapply inv0_of; eassumption.
  Qed.
End Proofs0.

Lemma amemset0_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (junk : list byte),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2224)%Z -> (KHIGH <= lo)%Z ->
  ro_cells asegs m AddrA.a___asan_memset_1 [C8 (Z_to_bv 64 AddrA.d__ZN6__asan21replace_intrin_cachedE)] -> ro_cells asegs m AddrA.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m AddrA.d__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 AddrA.f_memset)] ->
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  bv_unsigned a2 = 0%Z ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  evtF asegs RNG (amemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f___asan_memset) fc None m (seg_rom asegs)).
Proof. intros. eapply amemset0_body; eassumption. Qed.
End CANSEC1.
