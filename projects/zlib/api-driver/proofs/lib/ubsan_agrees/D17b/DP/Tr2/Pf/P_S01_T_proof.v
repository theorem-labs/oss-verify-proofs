(*                       (api r2          PLAIN, lps         ): D17b/DP/Tr2/Pf/P_S01_T_proof.v = the proof of segment P_S01_T
   (D17b/DP/Tr2/Seg/P_S01_T.frag_T_stmtP), made from the 11-15 D17b/DP/Sp/P_fr_T.v by                       the r2 walk
   (Tr2/Pf/P_tr_T), frame 1328, band A at SPF+80, the op spill word and the FNV prime at SPF+264 / +272, line @280,
   cfgA in s6 and L in s10, two spine flags.
                        (   , P_S01_T split;                     ; SUPERSEDES           's         ): proof-only.
   frag_T_proof's Qed (3.1 s u) is split: EXT's proof and the tail after EXT are Section lemmas frag_T_ext /
   frag_T_tail; three local fixes (lazy 4096 cell size, clear - SP16 before two div/mod lia). Statement unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_tr_T.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S01_T.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_S01_T_proof () := KReplay.lz_vm "#$&HI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!u/=Z00!sD,4Init9Datatypes4list!sF/5Lists7ListDef6Forall!sg45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vm>Z01!s`>t!s`@2C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Prelim7zlength!tP<3pow!sC=add!v/82eq!w2>3nat00C!sE;6!ta%K!se@2!sEA1C!{I@;bv_unsigned!vaW3Lib8RunConst4ATOP!vB=sub!sC<6modulo!vb9or00!tkW7DslSpec7D!sF$D:hdr_config!suW6Common8DrvAgree6zbytes!uJ=to_nat!xl<6option!uRY3Lib5Frame3stkC:!{dVD17b2DP5DPImg5psegs!tX[3Arr4u8ro!}=\5Stdio8to_!vs%!tW[Mem7mem_inv!v3e<PDSL_STATICS!sue8PAEF_EXT!sqe:!sq$BLOCK!vI[4Step8rw_cellsK!#8^@2I!zb[Cells4cell00K!skf1!txB1!t3g5!~3<8ltb_spec!~5<8BoolSpec!#;O=3ltb!#<p<bool!~t]4Exec3evtI!#?89?!s<2>Riscv!sE+=machine_state!#>#92ex!tp]6MState2MS!#5PamkR!#:}@7Z_to_b!~i`:RMallocRep4RATPC<!sr]3Tr22Pf6P_tr_T5t0_c!y;=6shiftrK!#96B2!#=O[PropExec7seg_rom!wUa5munch!{==prod!#Gv-!sF81!wq`F_!wq$injEALLOCINJ_EXTEND_DEPTH!uWbwmono!toW!#>y%3Dsl8DslBytes4byte!ssf!|Z$9sched_ext!#D|13Nat3sub!#E;;3app!sC,!#Ic03map!#45_8evt_!vS[!xD6D!s/'_extend_post!t&jO!t&+!s/$!t0'null_specC!#5^68eq_ind_r!#5ba<!#HS&_lit!#Es]7RunDraw:atop_rangeC4!#3f%9micromega;ZifyClasses7rew_iff!#45<of_nat!#:j<max!t2B5mkrel!v_87iff_sym!t,34Znat5Nat2Z7inj_iffK!#:#8q01!tME!{K$!sK48ZifyInst@!uZ%_!#I$$_eq!t]>9is_nonneg!#>c<max!#>c%!tB4:ZM!tr,!s]$!xP$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#:g<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#Vv<!v>%!uvG3!t\I5!t\E7!sIE4!sIE3!y%<8B!u&&!sH6!|6-CZ!sT$Checker_soundK!#I^@1!sxA=!sx0!sR6!|-&4find!#6`76!#:A$!#:?a6ret_pc!#7&9x!#NU3!#aF,1!#GXe=P_S01_T_proof?!#@|'_shor!#YY25Peano2le!~B8!#8h-;!#;C%_rev!#8A=6inj_le!{8F6!{8I1!wTb;!wT%_even!uY69SatDivModCZ_mod!#:N%!#:UB>pow_po!#:}&!#O_74True!#R8=:pow!t6C7div_mo!zm93no!#?R>ul!sC=div!sC<=mod!uR$bound!sMAneg!sM25!vu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vl=!x|\9LiaTuning9zify_done!#:U;:comparison!x->7!sL%!{R7!#>N:!#7lD!#?K%!#7$>3Po!#Zz/!#lR53!}6F!#8VE5!{>85False00!#4Ztbytes_at_firstn!#N&:5skipn!{`>in!#dC^8!tU'!uWt>!uW+!u8%!t-e8P_fr_lib?!#g5&_!#qS%!u2t!t/+!u2%!wb:6!x%&!#PwhJ!#Pw8!#Pr53Nat!xg$!#:d@6mkapp2!#46+!yQ$8PeanoNa!sl,!#MyA!sI/!si7!#qv5!si-;inj_sub_max!{+<8min!u_&!t7'!w/$4List<!xS%!wQ'!sG5=!sG&!wT%!#3|J5!sOK7!#@k8or!#@PuF!#@P+!uD%!z?3!tP-8!#@/$flC3!#cr$7tactics<f_equal_help!vO7:!vO&map!|Iu!u-&min_le!wv8:!sI'ap".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** pure facts: the decoded mode, slices of the content *)
Lemma land3_mod4 : forall c0, 0 <= c0 < 256 -> Z.land c0 3 = c0 mod 4.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => Z.land c 3 =? c mod 4)%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_terse_testbit : forall c0, 0 <= c0 < 256 -> cfg_terse c0 = zb (Z.testbit c0 2).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_terse c =? zb (Z.testbit c 2))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_step_max_shiftl : forall c0, 0 <= c0 < 256 -> cfg_step_max c0 = Z.shiftl 1024 (2 * ((c0 / 8) mod 4)).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_step_max c =? Z.shiftl 1024 (2 * ((c / 8) mod 4)))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Lemma bytes_at_skipn : forall m A bs k, bytes_at psegs m A bs -> (k <= length bs)%nat -> bytes_at psegs m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk. rewrite <- (firstn_skipn k bs) in H. apply (proj1 (bytes_at_app psegs m A _ _)) in H. destruct H as [_ H].
  rewrite length_firstn, Nat.min_l in H by exact Hk. exact H.
Qed.
Lemma bytes_at_firstn : forall m A bs n, bytes_at psegs m A bs -> bytes_at psegs m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app psegs m A _ _)) in H. destruct H as [H _]. exact H.
Qed.

Lemma to_bytes_firstn : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite firstn_map. reflexivity. Qed.
Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma zbytes_to_bytes : forall l, zbytes l = to_bytes l.
Proof. reflexivity. Qed.

Lemma sched_ext_firstn_skipn : forall cfg : list Z, (2 <= length cfg)%nat -> sched_ext cfg = firstn 4096 (skipn 2 cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn in H; try lia. unfold sched_ext. rewrite ltakeN_firstn. reflexivity.
Qed.
Lemma sched_ext_short : forall cfg : list Z, (length cfg <= 2)%nat -> sched_ext cfg = [].
Proof.
  intros cfg H. destruct cfg as [|a [|b [|c e]]]; cbn in H; try lia; try reflexivity.
Qed.

Lemma firstn_min_len : forall {A} (n : nat) (l : list A), firstn n l = firstn (Nat.min n (length l)) l.
Proof.
  intros A n l. destruct (Nat.le_gt_cases n (length l)) as [LE|GT].
  - rewrite Nat.min_l by exact LE. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all, firstn_all2 by lia; reflexivity.
Qed.

Section FrT.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.

  (**               (P_S01_T split): EXT's proof (          's text, l.156-182 of         ) as a Section lemma, so its
      kernel check is this lemma's Qed, not frag_T_proof's. Made from a Show dump by             's                  
      (premises = the context entries the text uses, with their names; a let-bound name is a variable with its equation);
      image addresses written by name. *)
  Lemma frag_T_ext :
    forall (sp : word)
      (gp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (A : Z)
      (cap : Z)
      (L : Z)
      (content : list Z)
      (AB : Z)
      (lo : Z)
      (FBC : Forall (fun c : Z => 0 <= c < 256) content)
      (LC : zlength content <= cap)
      (CAP : cap <= 2 ^ 26)
      (L0 : 0 <= L)
      (L6 : 6 + L <= zlength content)
      (el : word)
      (ext : list byte)
      (LEXT : length ext = 4096%nat)
      (usp : Z)
      (Eusp : usp = bv_unsigned sp)
      (SAB : usp <= AB)
      (AB47 : AB <= 2 ^ 47)
      (CE : ATOP <= lo)
      (LO : lo <= usp - (1344 + 65536))
      (SP16 : usp mod 16 = 0)
      (HPE : AddrP.d_allocinj_ext = AddrP.d_allocinj_ext)
      (HPB : AddrP.d_allocinj_armed = AddrP.d_allocinj_armed)
      (AL : 140735332483072 <= ATOP)
      (R1 : 0 < A)
      (R2 : A mod 16 = 0)
      (R3 : 0 <= cap)
      (R4 : A + cap <= ATOP)
      (R5 : A + cap <= 65536 \/ AddrP.img_hi <= A)
      (config : list Z)
      (Econfig : config = hdr_config L content)
      (SPR : 0 <= usp < 2 ^ 64)
      (LEN : length (zbytes content) = length content)
      (CLEN : length config = Z.to_nat L)
      (FBCF : Forall (fun b : Z => 0 <= b < 256) config)
      (m1 : mem)
      (y12 : word)
      (ST1 : stk psegs m1 lo (usp - 1328))
      (PB1 : u8ro psegs m1 (A + 2) (to_bytes config))
      (MI1 : mem_inv psegs m1)
      (HPS' : PDSL_STATICS = AddrP.d_dsl_alloc_armed)
      (HPE' : PAEF_EXT = AddrP.d_allocinj_ext)
      (HPB' : PAEF_BLOCK = AddrP.d_allocinj_armed)
      (AEFc1 : rw_cells psegs m1 (PAEF_BLOCK + 16) [C8 el])
      (AEFd1 : rw_cells psegs m1 PAEF_EXT [CB 4096 ext]),
    evt psegs (fun ms2 : machine_state => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem), ms2 = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3' t4' t5' t6') FR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) fc None m2 (seg_rom psegs) /\ munch [(usp - 1328 - ALLOCINJ_EXTEND_DEPTH, usp - 1328); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 /\ wmono psegs m1 m2 /\ mem_inv psegs m2 /\ stk psegs m2 lo (usp - 1328) /\ rw_cells psegs m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))] /\ exists rest : list byte, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegs m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]) (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None m1 (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_S01_T_proof ()) [] "#<Y{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%^g002;Q!tV$2gS1;!tM$!tE&<O1Q1:O2Q10Q11Q17O1O1g003LS1=Q!s%$g003jS1>Q1=O1!s9+4JS1?!s4,kS1@g005FS1Ag005bS1Bf0O2g006@S1Cf0g006\S1D!uv'8!tO%EO1O2O2S1Fi201cpB0120f2O3Q!so$7:S1GQ1=f3O2f5O2Q1Af6g008BS1HQ!st&!uB&I!s6';!s+'!s?&JO1S1K!s2%LO2S1M!so$Q1Bf6O2S1N!t:%8_S1O!sj$!sW$Pf7O2Q!tL%6O2O2!vl$>!vH'!wr$QO1S1RO1S1Sg009<S1Tg009VS1Ug00:5S1VQ1Rf0O2S1Wg00:US1XQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00;4S1Y!$\<$ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1eO3Q1=Q1TQ1=f0g00;SS1fQ19fUO!%c#$f1f;!%br$<Q1HQ!%b`%;!s%'<O1S1gO1S1h!sx%iO2S1j!sX$g00<=S1kp,2rcO1f<!sn%=g00=CS1lf4Q!%bk%!%g^2!%cf&!t+$mO1S1n!u03o!s_:!s%%E!sO,p!s\/qO2S1r!%cp$T!%fV$=`S1sf5!su$6O1S1tO2Q1BO3!sH%!t51;!th'2!uz-!sA2;Q!%i`$uO1S1v!u+1w!s5/!s;'xQ1x!t=T!s;+!t5$y!s~5!t21zQ1z!x>$!vU@!s%P;!s%:!sA>!s%5!%i5%{O1S1|!u3;}!s?9!s$OS1~Q!zH+O2S20Q1CQ1BfG!xy'Q1sfHQ!xl-AQ1BfH!%je%OfJfIO2!sj/g00>@S21!sF&KfJO2Q1q!sW&D!vcL!s+%K!u8D22fK!zx%!%nf&T!s1'!}q$>Z!tR%O3Q1@!u5&@O2Q1Cf@!}q-8O1S23O2S24!{n+UQ1VQ1Rg00?iS25fLO1O2!s:$=fL!sx%!sL+=f3!ur$A4S26fNO1O3Q!%p5&Q1Fi211bpB0121f4O3!%qR$ATQ1RO1pB1000S27!s<%B6S28g00C8S29f1fOQ1lfF!vY4!yl+mO1S2:!v43;O2O4g00D@Q29f2Q1OfUQ1I!tr$EAS2<f8O1!sH$FIS2=Q29f3!~]-GM!#40?!}g6!}a'g00H\S2>!}t-g00IgS2?!|{$g00K4S2!te$7Q1OQ2?!yu$S2Ag00L:S2Bg00LZS2Cg00M_S2DfOO1g00NdS2EQ2CO1O3O4Q!si%8Q2>Q2BQ!sT$ODS2FQ1efOO2Q!sR-g00PIfZ!#7J&!|l%2G!v'$PkS2HQ1CfZQ2!{\$AQ2GfZ!sB$QOS2I!s?&O3Q2If[Q!s]&QlS2JQ!s`%\!s`/\!sE$RLQ29g00SMS2Kg00TTS2L!%w>%!s/~!s/I27Q27!{t$TQ2Kf@g00TnS2Mg00V0S2Ng00W2S2OQ19!#6w3!z;2!s8+h!y$6!s$&S2PO2S2QQ!sx&lfcQ2;O2S2RO2p+01H!s@%g00WXO2S2Sf?f>f=!s<+XdS2TfoQ2<fT!#4U$UO2!sD+Z4S2VQ2!{D%O2f<f;f:f9f8f7f6f5p+01@f~f}f|!tO'Ofq!sS'{fzfy!s>%foO2fxf4f3f2f1OOfsQ2Qfrg00ZTS2WQ1:O1S2Xf0g00[6S2YQ29O1O7O3Q1@g00\?S2ZQ!z|$]C!~W%O2S2[g00]cS2\!~j'lQ2Rg00^CS2]O2Q2RO4!{#$[Q!sJ+2>!|#$>!wD$pO1S2^O2S2_!sP6A!|Q'!wn+JO1S2`!wA$2O4!{m$[!{m$3S2aO3fNf0!u%'_`S2bQ29!s:+Q!~h%0O2S2c!s6$8!s6$fl!tv%1@!},&0Q2A!},%Q2D!vv'Gg00`dS2dg00b1S2e!wu%O2O1!}D/!zJ$S!s%$@!#6@&Wg00cCS2fQ1eQ1VQ2dQ2efU!se&3!tD&1!~K+Q!~F$g00cZS2g!#7K$d7S2h!v6$R!t`$QO1S2i!sn'4f0O3!~u1O2i224restpB0122O!s$0i232m2!s@$3O2i243t6'!s5$!s_$53t5!s5%5O2i263t4!s5%6O2i273t3!s5%7O2i283a7!s5%8O2i293a!sq&9O2i2:3a!sq&:O2i2;3a!sq&;O2i2<3a!sq&<O2i2=3a2!s5%=O2i2>3a1!s5%>O2i2?3a0!s5%?O2i2@3t!sS&@O2i2A3t!sS&AO2i2B3t!sS&BO2i2C3ms!uf%CS2jQ2MQ2NQ!}m/R!}m&kO2S2lfvQ2Sfuftfs!sI&2Tf^Q2<fC!}[%mO2S2n!sB'VQ2m!}+&S2o!s<'JQ1=f1Q1BQ1OQ1Of`!sI$S2p!s-&qn010!s#$20000!~U'!s_0lf^!sT&r!sT3f<!u4+!s%$GQ1=f]O2Q1PO2f^!t[%sfrfqfpfofnfmflfk!t2'pO2S2tfjfifh!#3&%!}>$ufgfffefdfcOOfb!t1'!#Ey7!s/2!s2$!#=D2!s$22S2vfaQ2Xf=Q!#3l,f1Q1Cf]!#9w&dSS2w!#9[$eYS2x!wp$!w[%Q2nQ2!uD-!u9+ufgfbfaf[Q1BfTf=OFQ!xW0!xB1nQ!wn+1BO2S2yQ2yf<Q!vO7!t10!v:0!uA5g00g5!t><!t3R!uF$=f[fUfTg00h\S2zQ1=Q2k!s+$8Q29f>f\f0O4i2D1z!{F$Df;Q1f!xR$lO2S2{g00i:S2|Q2kg00jFS2}!#FO%Q1@Q20Q1A!#Fb+!#JJ~!#JJ$;Q!#ISg2~O2S30O2S31g00kTS3!#FW-=fDO2S33Q26f_!#CG/l;S34Q33O1S35g00l[S36Q1Bf_O2O3S37g00m8S38!sq$!#S/$UO1Q34!si%O1!s?$Ug00m]!#Jf%34f1!sI$f0!t:+Uf1f0O3g00n:!s1$2O3i2E1y!wl$Ei2F1x!s1$FS39Q33Q!t\$n]S3:!sy$5O2!u3&!s5$!tq$!ue$;!s\'<f_O1g00o7S3!#<m$U!#<$&6Q1=f0!sO%Q34Q3<g00o\S3>f_f_Q!t1$!ug$<O<f@O4S3?Q37Q!va0RQ25!vZ$2S3@!vs&_O2S3A!#Qp'34Q3@O1S3B!s1$AO1S3CO3S3DQ!v^?39Q3@Q3B!tV%Q3BO2Q3AQ3C!s7'CO2O<fBO4S3EQ3Dg010IS3F!te,`!te%GO1S3H!#Lg$!tP$!s7$IO2S3JQ!sV&=faO2S3KO1S3L!sQ-!s7$MO2S3N!sQ,HO2S3OO1S3P!sQ-O!t<%Qg010nS3RQ1BfdO2S3SQ2!|S$!#Pf$d!#Pf'!wt%!sI$TfdO3O2!#N^$fdQ1B!sL,TQ1BO3O2O2S3U!s[&eO2S3VQ1=p-0p-0!x?&1=Q2Bg011PS3Wg012<S3Xg012hS3Y!{>$13QS3Z!sR$\O2S3[Q!s?$Q!s:&ZO2S3\!s:1XQ1Y!uP%]!s9'YO2S3^O3S3_O3S3`O3g014:S3a!#?D$3W!{F%>!s0$g014fS3b!sz$!s+,g015DS3c!#PG%S3df3g015bS3e!xo$O4f3Q!s2,1!sc'!s8%f3Q!sb%!v6$fO4O4g016@S3g!sF$g016^S3hg017BS3i!s;'7mS3jg018LS3kQ3kg018lS3lg019LS3mQ!sQ&Q3jQ!sG$Q!sB$:0S3n!sB;TS3o!uH%;?S3p!vB$~O2S3qg01;bS3rg01<IS3s!sA${O2S3t!t~$<lS3uO7S3vg01=LS3w!t27f5O6S3xO7Q2WQ3kO1Q3h!sN7Q!u59Q!s|:6O6S3yQ!uN9Q!uI$Q!u%&!wg$zg01>0S3{g01>W!sD$!ub%!|Y$|Q19O3S3}O4Q!uJ%~!u#F!tJF5O2S40Q!vc$?:S4!#5@$zg01?]S42!tV-oO2!s1'qO2S43O3S44O3!t`&!t[atQ3rQ40!sr4m!srV!tr%BO2S45!s}$!uJ&!s@&2;O2S46O3S47!t>'!sw@47Q3{Q!wA+O7O8O8S48O8O8g01@@!sb,lO2S49g01@bf0f2Q3:Q2Jg01ATS4:!#3{$!s6$B4f0f2O2Q4:O3dg01B`!u'%f1O3O4S4;i2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x1pB012Ji2K4__x!#H;$Ki2L4__x3!s4$Li2M4__p!sP%Mi2N4__p!sP%NS4<!#5I2!#]j%~f1O2S4=!#Zc$@f5Q1Cf1Q!#]c&Af4Q1lf2Q!#fd&Af4!&M'$!#^Q%Q1lf4!wA&>O2Q1CQ4>!se&!#]6$!s+812J!s+$K!s+$L!s+$M!s+$NS4?f!#An$Bf[O2Q30fd!#Az+f[f8fJfVfWO9i2O7__arith!vK$Oi2P3z48!s3$Pi2Q3H!s3&Qi2R5cstr1!s5$Ri2S!s5$0!s5$Si2T4cstr!s4$Ti2U4LEN!sB%Ui2V5C!s5+Vi2W5ATOPR!s5$WO2S4@O6Q!#Dj-1Af\Q1lf0Q2]O2S4AO!wL%DQ!#DK+31Q!#>T%EQ3DQ3HQ3JQ3LQ3NQ3PQ3QQ3SQ3UQ3V!ww,!#8p%!#8n&!#7~&ff1!#8=+Q!#7m%!}bYz!|c-!#3K$!&RH%2S4BQ!~q8!svK!s+&BQ46O3!~$'tO2S4C!s|+O8Q49Q4;!|$%!{t%!{k%!{c%!{[%S4D!v2'Af0Q1lf1!z[-1!#No$f2!zQ$!t1$!zF-!z4+S4Ef0f[fdfVO3!yR%!yK%!yD%!y;%!y2%!y&%!xz%!xq%!xh%Q1Af[Q1lQ2k!xV$O2eQ2{Q!x|%!xVX!}U,2BQ3WQ3XQ3`Q!#>\0S4F!xo3!s+/ff2!x{,S4G!s5/!y>P!#7EVq!#89/S4H!#<0:4O6S4I!#9Pa40Q3rQ3z!zQQ!#8w$2O2!sc0S4JO8S4K!z@I!#6_$!#6K,@Q4=f!z?&2f1!#fP%2f!#5Y4!#5M0Mf0Q30!#52,df8fWO5!zOYf5f4f9Q3!#f'$yO2S4LQ4LO]Q2KQ!#U=%!#Z/&S!#7X%MO2S4NfwQ2S!#Z%+_Q2<fD!~U%OO2S4P!#Z%+4O!#Z%&4Q!#Sh&!s}'Ofa!#@c$4RO2S4Sfkfjfi!#XN%_O2S4Tfhfcfbf\Q1BfUf>f0OGS4Ug01C?S4!#5B$!#Sd$!tw'T!tw&WO2S4XO2!x,$!#j-~!#j-^B!#^95e!u7&Y!#i$$JQ!#hs0Q2TfqQ2<fV!w6%Z!#]?+VQ4Z!#hi=Bp+01A!#hs%!wI,s!sY'}f|f{!wC&qO2fz!#ho+S4[fug01C[Q2QO1S4\ftQ2Xf0!#Ya+S4]O3S4^Q1@Q2Z!#gc21lf@Q2]O2f@O4Q2aO3S4_fP!#g2'bQ29!s5%S4`!s8$!#g:/n!s]$!#g9:y!#fs-S4aO4S4b!sQ,!#fF/fg!#eo2S4c!#e`-X2m!#c/$XO2i2Y2t6!s4$YO2i2Z2t5!s4$ZO2i2[2t4!s4$[O2i2\2t!#B5$\O2i2]2a7!s4$]O2i2^2a!sl%^O2i2_2a!sl%_O2i2`2a!sl%`O2i2a2a!sl%aO2i2b2a!#>G$bO2i2c2a!#C1$cO2i2d2a!#VP$dO2i2e2t!sP%eO2i2f2t!sP%fO2i2g2t!sP%g!#?=&f0Q4WQ2|!s+$!#9p/!#ZS0FO2S4dQ26fa!#ZS+Q34Q4dO1S4e!#S'%aO2O3S4f!#VdB4dQ4e!#VS%4e!#YG$aO1Q3<!s,%!#Y+CQ3>fafa!#Y#%a!#Y#%BO4Q4f!#X|5a!|0%gQ3K!u30gO1S4hQ3MO3S4i!u+DgQ4h!u+'hO2Q3KQ3M!#Xj&MO2O<fDO4Q4iQ!#Xb-b!tK%jO1!#Wa+4jO1S4kO2!#X1+cO2S4l!sK0lO1!sH/JO2S4m!sH0m!sH%RQ1BffO2!#XE/f!#XE1fO2S4nff!#XE,f!#XE-4n!#XE'!sX&gO2S4!#;x$<Q!#H%,]!#H%$f!#9u,]f8fLfXfYO9!#9yXO2O6!#7E~!#7E`A!#7E5d!#7E%p!#7E$I!#7E5pQ2<!#sW$S4q!#7E/q!#7E=!#7@&f}!#7B+r!sV'|f{fz!#7B%pO2fy!#7B-rftQ4\fs!#781!#6Y%!#725Q4pQ2]O2Q4p!#74%fO!#6z$s!#74+!s8&t!#744m!s^$S4uQ1@Q!#6h<f!#6h2!s$,!~3$X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&aO!#5{'!s-$c!s-&dO!#5i'!s-$f!s-&gO2!z1~!z1\!#<%<Q4Y!wu&Y!wu'!#;q%v!s_$!#;w6!sR$S4wQ!#:|-!w=~!w=F!w;~!w;\!~F%C!~F6f!~F&x!~F%K!~F6rQ2<fW!~F%y!~F0y!~F>C!#Bj1!~L,t!s\'!$+q,frO2f{!~L/zfvQ2Qfu!~LNx!yU&x!yU'Q!yU%{!~L,!s8&|!ya5o!s^$S4}Q1!$&q@!$&$%WO!$&gJQ!$&b1XO!$&b@Q2gQ1RQ!$&X+i!s\'!$&P7!z4$!#3{,!{h+3!s-&!sJ'5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&!#Zm&BO2f0Q!{f~!{f[D!{f6g!{f&~!{f%L!{f6sQ2<!w{%S5!$%f,VQ50!{f>D!{k2!{f,u!s\&!#;O1fsO2f|!{i-51fwQ4\fv!{iN~!{i&~!{i'R!{W$52!{i,!s8&3!{i5p!s^$S54Q!#;7?i!#;7~!#;7X!z%~!z%YE!z%6h!z%%55O2S56p+01MQ2Sf@!z+1tQ2<f!#ux$57O2S58!z/-7!#Vc&59!z27E!z72!z2,v!s_+:p!#R}3ftO2S5;f}!$<Y,xQ4\fw!z8M55!z8%55!z8'S!y~%<!z8,!s8&=!z85q!s^$S5>!z8Aj!z8~!z8X!z6~!z6J!z?;G!z?6j!z?&?O2S5@p+01O!#5E5vQ2<f[!z?%AO2S5B!z?-A!y^+C!z?7Gp+01F!zI,!z?,x!s_+!#5o8fvO2S5!s\$@!zE-zQ2Qfy!zEN?!zE&?!zE'U!z3%F!zE,!s8&G!zE5s!s^$S5HQ!#>BH[!#>B[\!#>BW\!#>B~!#>B~!#>B~!#>B8!{u=!{`-B!{`$5BQ!{4J!zz5!zp74\!zp:!zC%!z7/!z$%!#5G<l!#5G~!#5GP!x8~!x8PH!#5/5k!#5/%IO2S5Jp+01PQ2SfCf?!#5/-wQ2<!}/%S5KO2S5L!#5/,K!#4N'M!xy7H!x~2!#5/+!#Lr&S5Np!#<l6fwO2S5O!yE$!y=-{Q4\fz!#5/MI!#5/%I!#5/&V!#4u$P!#5/+!s8&Q!#5/4t!s^$S5R!z,Am!z,~!z,P!z'~!z'A!z=DK!z=6n!z=&SO2S5Tp+01S!#<F5zQ2<!$@$%5UO2S5V!z=-!$Xz&S5W!z=7Kp+01!{?$Ip!$Z=+Q1Of|!s_+X!za8fzO2S5Y!zY$!z=-~Q2Qf}!z=NS!z=&S!z='Y!z'%Z!z=,!s8&[!z=5w!s^$S5\Q!#<FH_!#<F[`!#<FW`!#<F~!#<F~!#<F~!#<F/!{l2J!{l6m!{l&]!#R8$RQ2SfEfA!{i/yQ2<f^!{i%^!#SP/^!#SP=!{^-!{I$!{c,{!#SP,!#EL3fy!s?%C!{]-}Q4\f|!{]N]!{]&]!{]'Xf!#wr/!s5,!{W0v!sX%!#6k?o!#6k~!#6kH!y\~!y\G!#6J,!#65,FfBf>Q5VQ!#5aI!#5O4!#5E64\!#5E9!#4p$!#4d-!#4U$!x#=p!x#~!x#H!w}~!w}8!x@MO!~v6r!~v&_O2S5`p+01W!#;d5~Q2<f!${9$5aO2S5b!~|-a!#;''c!y%7Op+01Np+01Mp!#`R$!#3#%p+01!#Qh+d!yU2!#3,%~O2S5e!yb$!yH,p+01CQ2Qp!#CO$!#36K_!#36%_!#36&]!#;[$f!#39+!s8&g!#3<4{!s^$S5hQ!#;mHc!#;m[d!#;mWd!#;m~!#;m~!#;m~!{l6M!{l6p!{l&i!#:3$UQ2SfHfDf@!{i,|Q2<!$'S%5j!#;d/j!#;d=!{Y%!{A,!#;d+~!#;d,!#<,3f|!#;}%!{Z1AQ4\p!#qe$!{ZLi!{Z&i!{Z'[!#;j0[!#;j8y!sX%!#6i?r!#6i~!#6i@!yQ~!yQ>N!yQ6q!yQ&kO2S5lp+01VQ2SfIfEfA!yT,}Q2<!$0\%5mO2S5!$rF,5!$rF'5of=!yZ5N!y_2!#6?/@!sb+pp!#KL6f}O2S5q!yr$!yc1B!yc&A!ycN!$Ij$Q5k!yc'\!#6,$r!yf,!s8&s!yi5z!s^$S5t!ylAs!yl~!yl@!yj~!yj/!z6VS!z66v!z6&uO2S5vp+01[!#=O4p!#;o$<fg!z9%wO2S5x!z9-w!yU+y!#4m6Sp+01Rp+01Qp!#ZV$!z9-E!sb+zp!#=~0!sM%!tK$O2S5{p+01L!z<1G!#=U%F!z<Nu!z<&u!z<'a!z&%|!z<,!s8&}!z<4p!|:$5uO4S5~Q!#=XHg!#=X[h!#=XWh!#=X~!#=X~!#=Xy!{l2P!{l6s!{l%60O2S61p+01XQ2SfKfGfC!{l0@Q2<!#B7$S62O2S63!{l,62!{0'64f?!{l5P!{E8!{l&B!sb$S65O2S66p!#>,6!tN$O2S67p+01I!{o1D!#7,%C!{oM6!$_I$Q60!{o'^!{]$68!{o,!s8&9!#7,4|!s^$S6:!#7,@u!#7,~!#7,8!yd~!yd5Q!yd6t!yd&!s'$<p+01YQ2SfLfHfD!yd0AQ2<fe!yd%=O2S6>!yd-=!yd+?f@f<!yd3Q!yi2!yd0C!sb+@p!#>46!tK$O2S6A!yv$!ya1E!ya&D!yaN;!ya&;!ya'_!yO%B!ya,!s8&C!ya5}!s^$S6D!yaAv!ya~!ya8!y_~!z4bW!z46z!z4&EO2S6Fp+01_!#=`8GQ2<fk!z4%GO2S6H!z4-G!yP+I!#=`6Wp+01Vp+01Up+01T!z40I!sb+Jp!#>40!z4,!t?$Kp+01P!z41K!#=`%J!z4NE!z4&E!z4'e!yz%L!z4,!s8&MQ!#=`6D!sa$S6NQ!#=`Hk!#=`[l!#=`Wl!#=`~!#=`~!#=`p!#FE<!#F0,NfJfFQ5xQ5yfBf>!#EYC!#ED4!#E79!#5c$!#E78!#Db$!#DV-!#DD$!#4s<x!#4s~!#4s0!wR~!wR+T!#475w!#47%OO2S6Pp+01\Q2SfOfKfG!#47/DQ2<!#Fb$S6QO2S6R!#47,Q!#3S'!#}z$;!x>1Tp!#3h6!#47%F!sb+!sM$!#;l3!tK$O2S6U!xh$!x`1H!x`&G!#47MO!#47%O!#47&b!#3}$V!#47+!s8&W!#477A!sa$S6X!ySAy!yS~!yS0!yQx!z/h[!z/6~!z/&YO2S6Zp+01c!#;@8KQ2<fo!z/%[O2S6\!z/-[!yK+]!#;@6[p+01!t'$Yp!#J>$!z/-M!sb+^p!#;l0!z/,KO2S6_p+01T!z/1O!#;@%N!z/N!$XS%6!$XS'i!yu%`!z/,!s8&a!z/8H!sa$S6bQ!#;@Ho!#;@[p!#;@Wp!#;@~!#;@~!#;@g!{Z2V!{Z6y!{Z&c!#f`$^Q2SfQfMfI!{W0FQ2<fj!{W%d!#h<-6d!#h<&EfAf=!{Q1!#Cf,p!#wW$!{Q-H!#h?,!#Zq3!tB$!sB%O!{K1J!#6T%I!{KNc!{K&c!{K'df!#hB/!s5,!{E3C!s[%!#6K?{!#6K~!#6K$!y&~!#Ix,!#Ic,RfNfJQ6HQ6I!#|Q$f:!#I4?!#Hw4!#Hj9!x'%!#Hj8!#H=$!#H1-!#Gw$!wA=|!wA~!wA$!w?o!w~q_!~&5!zo%!~,%eO2S6fp+01g!#:a8OQ2<fs!~0%gO2S6h!~3-g!#9}'i!#:a6_p+01^p+01]p!#Bt$!~6-!#BN+jp!#;50!~9,OO2S6kp+01X!y71S!#:a%R!~<Ne!~<&e!~<'m!#:O$l!~?,!s8&m!~B8L!sa$S6nQ!#:aHs!#:a[t!#:aWt!#:a~!#:a~!#:a^!{T2Y!#:X5|!{Q&o!#8v$aQ2SfTfPfL!{N0IQ2<fm!{N%p!#:X/p!#:X&HfDf@f<!{H/!#By$p!#5A'!{H0K!#:X,!#:|3!tB$!#:t%!{B1M!#5S%L!{BNo!{B&o!{B'g!#:X0g!#:X;F!s[%!#6=?~!#6=|!xquZ!xq6}!xq&qO2S6rp+01bQ2SfUfQfM!xt0JQ2<fn!xt%sO2S6t!xw-!%6k&S6u!#{n$f=f9!xz,Z!y#2!xz0L!sb+vp!#]h6!tK$O2S6wp+01S!y$1N!y$&M!y$Nq!y$&q!y$'h!#52$x!y',!s8&y!y-8G!sa$S6z!y1@p!#m9$!y4y!y2f!s/k!yz2c!#<C8G!y}&{O2S6|p+01k!#<C8SQ2<fw!y}%}O2S6~!y}-}!yA'70!#<C6cp+01bp+01ap+01`!y}0!$Np'71p!#<o0!y},SO2S72p+01\!y}1W!#<C%V!y}N{!y}&{!y}'q!yk$7!#4&,!s8&4!y}8P!sa$S75Q!#<CHw!#<C[x!#<CWx!#<C~!#<C~!#<CU!{K2\!{K9@!{K%76O2S77p+01dQ2SfWfSfO!{K0LQ2<!#T<$S78O2S79!{K,78!zg+:!#{<$f?f;!{K,\p!#DA6!{K&N!sb+;p!#<m6!tK$O2S7<p+01U!{K1P!#6J%O!{KM76!{K%76!{K'j!{9%=!{K,!s8&>!{K8I!sa$S7?!#6JCB!#6Jt!x~l]!x~9A!x~&@O2S7Ap+01eQ2SfXfTfP!x~0MQ2<fq!x~%BO2S7C!x~-B!xB+D!#zV$!#BH%!x~&!#J^$p!y'+!x~0!%Q['7Ep!#<q6!tK$O2S7Fp+01V!x~1Q!x~&P!x~N!%L|$Q7!%L}&fk!xl%G!x~,!s8&H!x~8J!sa$S7I!x~DC!x~s!x|]!s/t!yu2g!yu9K!yu&JO2S7Kp+01o!#<B8WQ2<f{!yu%!~\$M!yu-!#B]'7N!#<B6gp+01fp+0!w<%d!yu0Y!sb+!s5$!#<n,!yu,WO2S7Pp+01`!yu1[!#<B%Z!yuNJ!yu&J!yu'u!yc%Q!yu,!s8&R!yu8T!sa$S7SQ!#<BH{!#<B[|!#<BW|!#<B~!#<B~!#<BL!#Y{<!#Yc,ZfVfRQ6hQ6i!#yD$!#_#%!#Y4:!#Xw4!#Xj9!#5$$!#Xj8!#X=$!#X1-!#Ww$!#45?E!#45l!vic`!#3,8D!#3,%TO2S7Up+01hQ2Sf[fWfS!#3,/PQ2<!#YW$S7VO2S7W!#3,,V!~I+X!#y5$!#?~'!wX$`p!#Gz6!#3,%R!sb+Yp!#:K6!tK$O2S7!x&%!wz1T!wz&S!#3,MT!#3,%T!#3,&n!~s%[!#3,+!s8&\!#3,7M!sa$S7]!xmDF!xmk!xkT!s/}!ym2k!ym9O!ym&^O2S7_p+023!#9t8[Q2<p+01@!yp%`O2S7a!yp-`!y4+b!#9w6!}~$!~=$ip!zz%!yp-]!sb+cp!#:K0!yp,[O2S7dp+01d!yp1_!#9w%^!ypN^!yp&^!yp'y!y^%e!yp,!s8&f!yp8X!sa$S7!$b+$!#9wC!vV+!#9zVp+01A!#9}V!s_'!#:$~!#:$~!#:$@!{E2b!{E9F!{E&h!#bg$jQ2Sf]fYfU!{B0RQ2<fv!{?%i!#dI-7i!#dI&QfM!#^Q,!{9$!#WI,!zF&!{9-T!#dI,!#m73!tB$!sB%[!{31V!#5}%U!{3Nh!{3&h!{3'pf!#dI/!s5,!{,3O!s[%!#5tBH!#5td!xDZ!#\u,!#\],^fZfVQ6~Q70!#wF$!#??+p!#\-6!#[q4!#[d9!wB%!#[d8!#[7$!#['-!#Zq$!vX@I!vXcQ2!#8_l!s/b!wa2o!}#9!%|x%7jO2S7kp+027!#9F8_!#9F%!%}/$7lO2S7m!}0-l!#8b'n!#9F6op+01np+01mp+01l!}30!$tg'7!sM$!#9r,!}6,_O2S7pp+01h!xu1c!#9F%b!}9Nj!}9&j!}9'}!#94$q!}<,!s8&r!}?8\!sa$S7!$e3$!#9FGD!#9F^E!#9FZE!#9F~!#9F~!#9F:!{<2e!{<9I!{<&t!#7[$mQ2Sf`f\fX!{90UQ2<fy!{6%u!#9=/!%\&&!#w=$!#[D+p!#T?'p!#4g'!{00W!#9=,!#9a3!tB$!#9Y%!{&1Y!#4y%X!{&Nt!{&&t!{&'s!#9=0s!#9=;R!s[%!#5cBK!#5c\!x3Qf!x39J!x3&vO2S7wp+01nQ2Sfaf]fY!x60VQ2<fz!x6%xO2S7y!x9-!%Rp'7z!#v]$!#>U+p!#YZ0p!#3S$!x<-X!sb+{p!#oJ6!tK$O2S7|p+01_f5!xB/Z!xB&Y!xBNv!xB&v!xB't!#44$}!xE,!s8&~!xH8S!sa$S80!xKDL!xK[Q2!#:S~!s/P!y]2s!y]9W!y]%81O2S82p+02;!#;$8c!#;$%H!y`$83O2S84!y`,83!x|'85!#;$523p+02!t-$1p+020!y`0e!sb+6p!#;T0!y`,cO2S87p+01l!~|1g!#;$%f!y`M81!y`%81!y`&S88p+01B!#3&/!s81!yc3`!sd%!#;$KH!#;$^I!#;$ZI!#;$~!#;$~!#;$1!{32h!{39L!{3&9O2S8:!y~&Sfcf_f[!{30XQ2<!#d<$S8!sX$<!{0-;!zL+=!#u}$!#\H+p+01hp!#U'6!{0&!&=j&S8>p!#;O6!tK$O2S8?p+01af7!{0/\!#5j%[!{0N9!{0&9!#5j&vf0O3S8@!#5j+!s8&A!{,8U!sa$S8B!#5jCN!#5jT!x:Hi!x:9M!x:&CO2S8Dp+021Q2Sfdf`f\!x:0YQ2<f}!x:%EO2S8F!x:-!$~;'8G!#u9$!#@>+p!#Z\'p!x?+!x:0!$T_'8Hp!#;M6!tK$O2S8Ip+01bf8f4!x:,]!x:&\!x:NC!x:&C!x:'w!x$%J!x:,!s8&K!x:8V!sa$S8L!x:DO!x:SQ2!#:[~!#:[4!s/>!yU2w!yU9[!yU&MO2p+02?!#:s8g!#:s%L!yU%N!#Fe-8!$$F&!#:m67p+026p+02!s5$4!yO0i!#Fe+!#;>-!yL,g!sB%0!#:g0k!#:g%j!yINM!yI&M!#:g'!sq$F!#:g3F!#:g;d!sd%!#:gKL!#:g^M!#:gZM!#:g~!#:g~!#:g$!#i5<!#hu,ffbf^Q7aQ7b!#ss$!#[T+p!#hC6!#h-4!#gy&:f6!#gy-!#49$!#gy8!#gL$!#g@-!#g-$!#3F?Q!#3FL!u}?l!}r9P!}r&PO2S8Q!|n&Sfgfcf_!}u0\!}u&A!}u%RO2S8S!}x-!#rB'8T!#sa$!#=b+p+0!t;%!#YE3!}{&!%[S&S8!#tM$p!#8s1!tN$O2S8Vp+01ef;f7f3!w9'`!w9&_!~%NP!~%&P!#8L&z!#8:$W!}~+!s8'X!}~8Y!sa$S8Y!x+DR!x+KQ2!#8;~!#8;F!yP;{!yP9_!yP&Z!#6_$C!#8D8k!yM&P!yM%[!#8D/[!#8D=;p+02:p+029p+028!yG0m!#8D,!#8m,!yD,k!sB%4!#8D0o!#8D%n!yANZ!yA&Z!yA&p+01J!#8A3J!#8A;h!sa%!#8AKP!#8A^Q!#8AZQ!#8A~!#8A{!zg2n!zg9!'A&%8\!y&%6Q2Sfifefa!zg0^!zg&C!zg%]!zg0!#y]&!#r`$!#ZZ+p!#gq0!z8$!zg0`!#_l,!#zb3!tE$!sB%g!#r{$!zg'b!#5&%a!zgN\!zg&\!#5&&|!zd0!s5-!za3[!s[%!#4yBT!#4yDQ!#l\?!#lD,jfffbQ7mQ7n!#qK$!#<o+p!#kj6!#kU4!#kH&!$24$2!#kH&!vV%!#kH8!#js$!#jg-!#jU$!ul@U!ulCQ!#7_~!#7_^p!$Jp$!{y7!'Tl%8!z<%2G!#7b8o!{y&!'T`$8_!{y0_!#7b=?p+02>p+02=p+02<!{y/21!#7b,!#83,!{y,!$b'$28!#7b/23!#7b$22!{yN!$'3%8^!#7b,N!#7b3N!|#<l!sa%!#7bKT!#7b^U!#7bZU!#7b~!#7bu!~|/q!z^9U!z^&`!xy%9Q2Sflfhfd!z^0a!z^&F!z^%a!z^0!#wp&!#p|$!#W5+p!#dE'p!#3o'!#7Y/c!#7Y,!#7}3!tE$!#7u%!$M]%4!#4%$e!#4%%d!z^N`!z^&`!z^-@!z^4@!z^<^!sa%!#4qBW!#4q<!wP,r!wP9V!wP&bO2S8c!}e$Q2Sfmfife!wS0b!wS&G!wS%dO2S8e!wV-!%$3&S8f!#pG$!#<6+p!#h}0p!#4%$!wY-!sb,gp!#}S6!tN$O2S8hp+01k!$09&!w_%f!w_&eQ2Xf1!w_Ib!w_&b!#UA'ip+01Af1!wb2!s8,=!}j$O2S8j!wl,!$+m$!sn%!#3L'1Q2AQ4aO4!~G:p!#c>$!wy9Q!#9d~!#9dbD!yZ9!&Y%%8!#Hc%K!#9d723!yW&!&Y/$8l!~+0l!#9d=Cp+02Bp+02Ap+02@!#9d/5!#9d,!#:5,!yN+23!sB%<!#9d07!#9d%6!~+N!%i@%8k!~+-R!~+4R!~+;20!sa%!#9dKX!#9d^Y!#9dZY!#JH~!#JHvTQ2Kft!zX9X!zX&mO2S8n!xv$Q2Sfofkfg!#54/d!z[&I!z[%oO2S8p!z^-o!#4P'q!#oi$!#XP+p+024p!#b}6!#54%f!sb+rp!#:66!tN$O2S8sp+01m!$MN&!#54$h!#54%gQ2Xf3!zg02zQ2K!un9Y!un&tO2S8u!{x&Sfpfl!'dU&!un&e!un&J!un%vO2S8w!un-!&[m'8x!#mE$!#<Y+p!#f/'!us,!un0!%-`'8yp!#8K6!tN$O2S8z!v'$!$-x&!un%i!un&hQ2Xf4!un,Q2K!}X<!ur%Z!ur&!$pm%8!$pm&S8|p+01Ef5O3S8}!}k0!s;$!#85+5O2S8~!}u,!$sC$!sq%!}u+5!#8515!#855\!#858S90!#88~!#88a!&~=6p!#AY$;O2S91O2S9!{N$O!#8887!yk&!&Mq$93O2S9!$$m,9!$$m'9!$$m7!|`$Fp+02Ep+0!#5q+Op+029!sb+6p!#8j0!#8A+7O2S97p+02@!#8D0;!#8D%:!#8D1S98!#8G=9!$$p%91!#8G,V!#8G3V!#8G;4!sa%!#8GK\!#8G^]!#8GZ]!#8GLS9!#7j&!#8J~!#8JA!'Cq&012C!x&<8!$9r%8t!x&-D!+1V$!x&-!s8,!~^$4O2S9:!x4,4p+01b!sk%!x4+4!~^24!~^6[!#Cm;1@Q8}Q90Q!~d~!~d`!~b,!~J,p+01Cf~fzQ94Q95fvfrfn!#[2$f^fZ!}s8!}^5!}Q'!#[Z%!}Q'4\!}Q+F!#8>,!}Q$!z-~!z-Lf0!#9l>\!#5s%!%p'%9!%p'&S9!#ML$f7!z12Hf8!z1/8O2S9=!z1,8p!#>x$!t'$]!t'&>!z>/8!z>28!z>6_!z>9!tW0If9!tW/9O2S9?!tW,!sJ$g!tW&^!tW&!'E+/9!tW29!tW6`!tW7!{b~!{bk!#;F-o!us&AO2S9!{2$S!{z&G!|#&!#;L/;!#;L%!'rC$9CO2S9D!#;L,!%w^'9Efz!|Y1p+02Kp+02Jp+02Ip+02H!#;L/!%x~'9!|y$!}'-!#;L+!tz$!s@$D!#eW&OOS9Hp+02?!||&>Q2XfJ!#B<-!~S+!uW+!#=w%9DQ9E!#=E6!tw4!tb5!tU'!#<{/?!#<{%>!#NAL9A!|l&A!|l+Ip+01Z!#<{3Z!#<{;8!sd%1!#<{J`!#<{4S9J!#<~La!#<~&S9K!#=%Ra!#=%6S9L!#=+:M!s=&!#5|~!#5|E!wK'Kf;!#3`-<O2S9N!wU,!|+$j!|k&a!|k$!w_/<!#3]1<!#3]5c!#3]7!t@+=O2S9O!t@,=p+01k!t@&b!~,&P!tC/=!tC2=!tC6d!tC5Q!#4x~!#4xs23!uq&QO2S9Rp+02W!#4x%K!#4}+!#4{/?!#4{%!&4}$9SO2S9T!#4{,S!#4?'Uf~!#4}0p+02!~O$Np+02Mp+02!&T?/2!&T?'9Vp!#3V0!#4{+?O2S9Wp+02H!#sV&OOS9Xp+02C!#4{%BQ2XfN!#4{7!uZ+!#4{&TQ9U!#4{6!tw4!tb5!tU'!#4{/!&Uq%2!&UqM9Q!#4{%Q!#Eq,^!#4x3^!#4x;<!sa%!#4xKd!#Ju^e!#JuZe!#JuN!$@r&!#4o~!#4oE=Q29f!z1$Z!w:,@p+01n!#3C%e!#4]3@!#3@1@!#3@5g!#3@5!t-+Ap+01o!t-&!'Gl%9[!t1/A!t12A!t16h!t13Q!#4I~!#4It7!uo&\O2S9]p+02[!#4I%O!#4N+!#4I/C!#4I%!&#C$9^O2S9_!#4I,!$93'9`p!#L-&!#4N+p+0!t,$2Rp+0!}z%!&K9/2!$K|'9ap!#3#0!#4L+CO2S9bp+02L!#Lx$fVOOS9cp+02!&,'%2FQ2XfR!#4L7!u]+!#4L&_Q9`!#4L6!tw4!tb5!tU'!#4L/!&Lh%2!&LhM9!$,E%9\!#4L,b!#4L3b!#4L;@!sa%!#4LKh!#4L^i!xj%d!#4OVi!#4ON!'=?&!#4O~!#4OE!w,$Cp!$&L$l!v]$!|F&f!w:/D!#371D!#375k!#373!se+E!se2E!se6!'3W1Q!#3t~!#3tt;!vT&gO2S9hp+02_!#3t%!#3y,!#3t/G!#3t%l!z0%iO2S9j!#3t,!$P~&S9kp!#P$,!#3y+p+02Wp+02Vp+02Up+02!&AP/2!&AP'9!tq$!~R-!#3w+GO2S9mp+02P!#Ys&OOS9np+02!%wg%2JQ2XfV!#3w7!u`+!#3w&jQ9k!#3w6!tw4!tb5!tU'!#3w/!&C#%2!&C#M9g!#3w%g!#3w,f!#3w3f!#3w;D!sa%!#3wKl!#3w^m!#AEZm!#3tNo!s=&!#3t~!#3tE!uX$G!~k2H!~k6!'$P1Q2z!}B$QQ!~n~!~nL!~wP?!~w&pO2S9qp+02c!~w&W!~|,!~w0K!~w%20!~w%rO2S9s!~w-!'nQ&S9tp!#N#0!~|,p+02[p+02Zp+02Yp+02!&92/2!&92'9up!}U1!~z,KO2S9vp+02T!#\>&!}K%Of@p+02NQ2XfZ!~v8!u_+!~v'sQ9t!~v7!ts4!t^5!tQ'!~v0!&:]%2!&:]2S9w!~y?!'q+%9p!~y-j!~y4j!~y<H!sa%!~yK!x2%!~yZ21!~yZ!s_$!~yLx!s=&!#q7~!#q7C0121g01DaS9yQ!~<~!~<s>!~<&zO2S9{p+02b!~<&Vp!&55&N!~<0J!#>5%!&D?$9|O2S9}!~<-!'Al'9~p!&uj&Fp+01Bf}fyfufqfm!|B2!|?$!~<0!%^h':!zt$!#>_3!tW$O2S:1p+0!$Q[&f]!|i%N!|i&MQ2XfY!~=8!u`+!~='}Q9~!~=7!tt4!t_5!tR'!~=0!tR0!#>5Iz!~:&z!~:-i!~:4i!~:<G!sa%!#>5Ko!~:_0!~:[0!~:N:!$5o~!$5oG!z|$Q!~2~!~2I!~%G!+VK%:3O2S:4p+02a!~%&Up!&EG&!&,>/2I!~%&!&,A$:5O2S:6!~%,:!$>P&S:!&pJ$p!'D5&Af|fxftfpfl!|-2!|'$!~%0!'UT':8!|C,!|@$!~%,IO2S:!s0$Rfh!$5t$!|U%M!|U&LQ2XfX!~%7!u`2!~+$:6Q:7!~+7!tw4!tb5!tU'!~+0!tU0!~+I:3!~+%:3!~+-h!~+4h!~+<F!sa%!~+Ln!#I;^o!#I;Zo!~+O!}D'!~+~!~+9p+01B!}|~!}|A!}sG<!}s&!s'$<p+02`!{9&Tp!&_r&!&>%/2H!}s&!&>+$:=O2S:!&u_,:!#{_':?p!':?&Dp+01@f{fwfsfofk!{u2p!#Ge+!}s&J!sk+@!|2,!|/$!}s,HO2S:Ap+02Q!$uc$f[!|D%L!|D&KQ2XfW!}s8!u`6f=Q:>Q:?!}v7!tz4!te5!tX'!}v0!tX0!}vJ!$-=%:;!}v-g!}v4!&?y;2E!sa%!}vLm!}v_n!}v[n!}vOB!}v~!}v8f}!}k~!}k8!}b5!#\9&!#Ze,!#\9Ap!#^s1!#\B~!#\B2!#Xw~!#Xw0fy!wb~!wb/!#6=F:!#6=%CO2S:Dp+02^!wO&!#L0$p!'I5,!#35$F!#6=%!&}h$:EO2S:!%<Q,:!#oS':!'XM+!#L0,fi!x&2p!#@`+!#6:%!&a%&S:Hp!#pd6!tT$O2S:Ip+02O!#L0$fY!xQ%J!xQ&IQ2XfU!#6:7!u]<:FQ!u'&!z15!u$4!tk5!t^'!z10!t^0!#6@I!%>7%:C!#6@,e!#6@3e!#6@;C!sa%!#6@Kk!#6@^l!#6@Z!'#TMS:J!}T~!}T$fu!}L~!}CJ9!}C&KO2S:Lp+02]!zd&!#KJ$p!'[h+!}C&E!}C&!&k:$:MO2S:N!}C-!#`{':Op!#KJ5fh!{<2p!#@0+!}C&!'0o':P!{Q,!{N$!}C,!~b$!#_{$!$Z@&!{c%I!{c&HQ2XfT!}C8!u]<:NQ!u'0!}F2!u'4!tn5!ta'!}F0!ta0!}FJK!}F&K!}F-d!}F4!&m5;2B!sa%!}FLj!}F_k!}F[k!}FOR!}F{fq!}>x!}5G8!}5&SO2S:!yq$\!zV&!#Jd$p!'{+,!z9%D!}5&!#~z$:UO2S:!'|0,:!&T>':Wp!#Jd5fg!{'2p!#wI+!}5&!',1':X!{@,!{=$!}5,DO2S:Yp+02M!$g?&!{R%H!{R&GQ2XfS!}58!u]<:VQ!u'2!}50!u'4!tn5!ta'!}50!ta0!}5J!'}}%:S!}5-c!}54c!}5<A!sa%!}5Li!}5_!#70%Z!}8Wj!}8O[!}8sfm!}0o!#J-5!$4:%!xo%!$4:Fp!$6q19_Q!$6?0!$4F~3Q!$0xlfi!vyf!#4qF6!#4q%\O2S:!vf$Z!vf&!#Fa$p!&2T$!#4q,B!#4q%!'^i$:^O2S:!$:Y,:!$:Y':!w@$!#I@/fe!w;2p!#>V+!#4n%D!se+ap!$HN6!tQ$O2S:!wb$K!%'=&!wb%F!wb&EQ2XfQ!#4n7!uZ<:_Q!u$3!yB+!u$4!tk5!t^'!yB0!t^0!#4kI!$:b%:!$:b-a!#4k3a!#4k;?!sa%!#4kKg!#4k^h!#>zZ!'`RMS:c!|ecfe!|]]!|TG5!|T&dO2S:!{J$Y!yx&!#Er$p!+Ad,!|T%A!|T&f!|T%fO2S:g!|T-!$|n':hp!#HQ2fd!zM2p!#=u+!|T&!$`6':i!zb,!z_$!|T,AO2S:jp+02J!${k&!zt%E!zt&DQ2XfP!|T8!uZ<:gQ!u$5!|T&!u$4!tk5!t^'!|T0!t^0!|TJd!|T&d!|T-`!|T4`!|T<>!sa%!|TLf!|T_!#6I%k!|WWg!|WOl!|W[fa!|OT!|FG!,IQ%:mO2S:np!$3A$!yj$!#E'$p!+:g+!|F&@!|F&!'b3$:oO2S:!%-r,:!%-r':qp!#Gb2fc!z?2p!$M$+!|F&!&g}':r!zT,!zQ$!|F,@O2S:sp+02I!%/{&!zf%D!zf&CQ2XfO!|F8!uZ<:pQ!u$75!u$8!tk5!t^'!|F0!t^0!|FJm!|F&m!|F-_!|F4_!|F<=!sa%!|FLe!|F_f!#9tZf!|COt!|CSf]!|;K!#Fr5!$aT%!x$%!$aTFp!$d01!$a]$!$cVF!$a]d!$^:LfY!v2B!#35F!,N5$S:uO2S:vp!$%7$!uw$!$4j,!#35/>!#35%!+<B$:wO2S:!'}n,:!'}n':y!#E~0f!#Cg2p!#<'+!#32%!+,%':z!va,p!$uM+!tN$O2S:{p+02G!%J=&!vs%B!vs&AQ2XfM!#327!uW<:xQ!t}J!th5!t[,!xP-!t[0!#3/I!+#K%:u!#3/,]!#3/3]!#3/;;!sa%!#3/Kc!#3/^!+>$'S:|!#32R!+>-7S:}!#35:~!{yCfU!{q9!{hG1!{h%;0O2S;1p!$#+$!y7$!$2Q,!{h0=!{h&!+5k$;2O2S;!'}j,;!'}j';4!#E:0f`!yd2p!#;M+!{h&?!sb+5!yy,!yv$!{h,=O2S;6p+02F!%B#&!z3%A!z3&@Q2XfL!{h7!uW=;3Q!t}J!th5!t[/!{h+!t[0!{hI;!+#D%;0!{h-\!{h4\!{h<:!sa%!{hL!x0&7!{k[!#5Z$;8O2S;9O3S;:!{qSc!{q8;;!{q:;<!{q;fQ!{i0!{`G0!{`&!yf$>p!$E7$!y/$!$0>,!{`0<!{`&!+D{$;?O2S;@!{`-!z|,A!#DT0f_!y\2p!$w~+!{`&>!sb+B!yq,!yn$!{`,<O2S;Cp+02E!%MQ&!z'%@!z'&?Q2XfK!{`8!uW<;@Q!t}J!th5!t[11!t[6!{`J=!{`&=!{`-[!{`4[!{`<9!sa%!{`L!x0&D!{`[!|H$O2S;E!#DYTbO1O4S;F!#D\I;G!{Z3fMQ9y!#Cp6!%4C%!wE%!%4C6!sH6!#B]1!%/b'fIg01E;S;H!|R>1!+ki%;!'On$2R!yv&!$&P&!|L0:!|L&!+kr$;JO!%]P,;!$9c&!#?i0f]p!#?T0p!#8Y+!|F&<!s_&p+!%L\5!tE$!sB%C!%dy&!zc%>!uz&=Q2XfI!uz,S;KQ;K!zi?!+s7%;I!zi-YfIO3S;L!zl0!s;&!'`s$=Q29fIO2S;!%1q,!uJ$7!sq$S;O!z|,I!z|B_!#@H^!+l92J!zvK!+l<ES;PO2S;QO2S;RO2S;SO!,yq$!vs$2Q;HQ;LQ;SfA!s1$MQ;Rf=!s1$NQ;Qf9!s1$OQ;Pf5Q2zQ1>Q2d!u\&d!,sP$!s-%@!u2,!vG9f0O2S;T!vBTf!v:1K!v:Df!v2Di2h1l!s5$hQ;H!xPE!ub%!xN5S;U!u5@YO2S;V!xE<f0!tq9S;WO2f1Q9yQ1SQ;Wp+020Q!~T%1!,]d%!s:$O2S;XQ!t0-I!t02!sL&!w61z!sk$e!s+$TQ1Uf0!si$i2i1n!tO$iQ3:Q1UQ;VO2Q;Xp+01oO6f0O4O4!#7x$!unBV!vT3!{?O!s]&!x1Be!}-,g01EV!s2$!uR&!&5j$:O1Q1Ug01G7S;Yf0Q1!&^~&i!,ci/g01GQS;ZQ;Y!s`&;O1!sS$Q1A!,^?$!s;%2S;!&7]$!,aV+;YQ34Q1Ag01H<S;\!sg-;[!,cEHp!&#3&;!,aw$!t:&O<S;]Q1ZQ1I!,b7%1IO2S;^O<!,ej1!~f%2S;_!tL,O!,cc,;_O1S;`Q;[O3S;a!,ccB;_Q;`!tA&;`O2!uI-3<!uS+]O<p+01\O4S;bQ;a!,eB4!tX'2S;c!tw+!vd%d!tm0cO1S;e!s1$dO1S;fO3S;g!tuDcQ;!,g`&;eO2Q;dQ;f!s7'fO2!to%^O4S;hQ;g!,e`-p+02<!ti%iO1S;j!,dw+!s7%kO2S;l!,eG'p!#LP&mO1S;n!sT-!s7$oO2S;p!sT/1dO2S;qO1S;r!sT-!'Km$;s!,e~$p!#bD%;t!,f+-!s<&!v>'6!sO/u!s0%3!,f5&!s5$!,f8-;u!-?W+;v!sd,AO2S;w!-?Z2!,~E34G!,}v-S;x!,}yAg01H^S;y!,~=N4I!-'wBg01IBS;z!-+n&4O2S;{!-5v'S;|!-#A;x!-+{C;zQ45!,}H&;}O7O!-#$`;{Q3{!,~Q&GO2S;~!--^U3|!--='!,~}OB012N!xB0!y`$f!x~&f0f1O3S<0O2S<!s?$!}-&f0!y>$S<2O2O2Q1Cf2!-g+&f!#V%$!-#Z@!-5{$f0!zB&C!-;W$<3!{%,CO2S<4!s0$f1f2p+01UO6!,m$RO4!,m&$!|g,_!&-@$[O6O2O6!#:/$!s$GQ4\g01IiS<5Q2P!,u90!#4o$!#3+$;jQ;lQ;nQ;pQ;rQ;sQ;tQ;vQ!|L$Q!-5U3!|:%!|5,!--qU!-?,$!yX&PO2S<6!z^'<!->zA<6!->z1!yQ;!#35$Q1B!t0&8Q1C!u}$4O2O2f!-9M$OS<9!waM!w_&!vg<!#8^0p!&$=$S<:Q!/$-$!#8L&<:O1S<;Q2^O3S<<!#8DB<:Q<!#;n%Q<;O2Q1eQ2^!s7&2^O2S<=O<p+022O4Q<<!#8D'p+024O2S<>!,v5-<>O1S<?!,vZ+!#8l&>O1O2S<@O1S<A!sV-!s7$!{R$C!#8l/?O2S<DO1S<E!sT-!'0u$<F!#8i/fO2S<GO1S<!-R6,<!&3B$<I!#8i+BO2!#8f2B!#8f4!tZ$J!s0%!#8f/B!#8f-<J!,wx1!}Y+K!-Lk$K4S<Lp!$>W$t!#A/$!sK%F!s3'!-;p$<M!s4'sp!$SY$!s<$N!#370g01KeS<OQ1IQ1iO2S<P!u;%!#@R$<Q!sk'iO2!s?'j!si'S<R!s/'S!sN'!s\$Tg01LMS<Ug01LiS<V!t,%f1O3pB0000i2j2HapB012jS<WQ<TQ<U!si'jO2S<X!#5#,jS<YQ!uk%;!uk2;O2Q!u`2=!-=]2000Q!uX%!{?%ZQ!uM+23!uM+!#^K$!uD%[!s/'\!th&!u8%23!u8,!u2']!u20!zw%^!u21_!tL&1LO2S<`!tL,1L!vs,M!tL,a!s/'b!tL01L!tL5c!vX1MO2S<d!tL1eQ<LQ2P!w`&fQ<8Q<T!vO+!s@,gO2S<h!vS/S<ig01MMS<j!sM,kg01MnS<l!zn&1I!#:>%m!/%I%=!sR$Og01NGS<nQ1Ig01NdS<o!sk,pO2Q<gO2O3!t8'qg01OAS<r!sK,s!vG$@Q<hQ1CQ<!&'O'<t!s['ug01OhS<v!s[,w!vn$I!|`&!}G%I!t:$Q1A!sk$B!y2,S<xg01POS<y!sh,zQ<m!}B'p!uR$!sS'{g01Q5S<|!sS,}!sS-gQ2P!sS,~g01Q[S=0g01R7S=1!s[+=2eS=3Q=2Q<jp!$Sf$tO2Q!vp,t!vp%=4O1S=5!s<%!}y&OQ<nQ1tQ<o!~2,O2Q<N!vj,Q<r!sB,!yt'tO2S=6!#9R+!|8%I!s?&7O2S=8Q1CQ=7!|K0Q<v!sN,!sr$!tj$2S=9!v{'t!sr&J!sr&:!w0%=:!w00Q<y!sK,Q=!#8w%!u=&K!t,&!w1+Q<|!s>-!sT+!t7%L!s<$!s0$!sV+=0Q=1!sC,S=;eQ=;!v~&[!sm&!vh-\!vh3\!vh'!t2%!s5'!vr2!s=%Q!vg5]!tE&<!vD%=<!vd7!sK%Q!vY5^!sd&=!vY&=!vY7^!vY8_!vY:_!vY8`!vY+`!vY5!sC%S=>eQ=>f4Q3:g01SCS=?g01SiS=@!y`'!uy$eS=AO1S=B!v&3a!sn&C!v&&C!sZ&f;Q!sX%D!sX3T!sX&E!sX&E!sX'BQ3:Q=?Q!tI&!~]$Q<QeS=FO1S=GQ<tf3Q<UQ<TfHf0f1O2i2k1!#9N$kS=HQ<TQ<dpB1!s5$IfIQ!s`%JQ<af6!s`&M!s`%!s['K!s[$^!s['LfN!s[&MQ<[f9!s[&S!s[1N!s[$X!s['OfT!s[&PQ<R!-YA3!-Np%g01TJS=QQ!-g]&U6S=R!s1&_!s-%V@!-SY&=SQ3[O3S=TQ3^O3Q!s^'!-gU&^O2S=U!s4']O2S=VO3S=!-P#$_Q3aO2S=X!vb$!-gd3!-ft1!-P;1!s<&2!s6'cQ1=f4O2S=Yf4!#Q<+O4f4!sI'd!s?1!-PQ\y!#NSD{!#NS+S=Z!#P4E!#S$:V^S=[!#J5T3|!#Qb/O6!#P^H<6!s]$2!xW%WBS=\!st&!#ST%nO2S=]O3Q3zO3!#Q+'S=^!uWYQ<!-SHa5!#R^/!u[I!s[&z!#S;,S=_!-k$Z!t8F!vY%<O2S=`!y'+a!-VY:7O6S=bO!v7e{!tH'gO2!v?3;}O8S=cO8!s$%!#V3KLi2l4__x!-J@$l!#VG;!s%&@f4Q1Cf!-'D$S=dO2Q<mg01WeS=e!#?}%=f!#C&-Q<nQ1If5O2f!#;3/!#DP+!~D%g!s?%!sj'hQ1@Q=gf8!#?F&f6O2S=i!t%%f5!#@M%j!s\/!s+8!-fT6l!#W]2C!#:;$24O2Q<hQ<pp+02n!s;%<gf:fNfOp!$;T&VO!vw%Oi2m7__sat5!#Wp$mi2n!s7&!-X~$ni2o2z!-g/$oi2p!sC&!-`l$pi2q!s7&2!s7$q!sN'r!s=&!-g?$ri2s!s7&!#TG$s!sN't2H!s8%ti2u2H!tS%ui2v3H1!sy%v!#Df+!vN%kei2w3H1!sR%wi2x3H1!t{%xi2y3H1!#YY$yi2z3H1!tx%z!sr%i2{3H1!tc%{i2|3H1!tM%|i2}2H!#V'$}i2~2H!-iX$~i302H7pB213!sP%ui312H!t>$31i322H!t=$32i332H!t<$33i342H!u6$34i352H!tA$3!tt%ti361!{3$36i37!v7%4!tJ$3!t8$!v=&!-jV$!vq%pi38!v`&!t=%!tm%n!s+$mi39!sC&!tx%!#XC/i3:5cstr!t]%:!s;$!#XR/i3;5LEXT!uV$3!y/%!-KF03O6i3<3EX2pB013<i3=3LC!s3%=!/+W$n201100001012!s/$!#N<$36i3>3ST!sS%>!sSE?3MI!sS%?!sSE@3WM!sS%@!sSEA3MU!sS%A!sS'1!sS:fuf0O6!s2&!sRBpB0123!tM712F!tM-B2u!sx%B!sREC2u5!s2$C!sRED2u4!s2$D!sREE2u3!s2$E!sREF2b7!s2$F!sREG2b!uR%G!sREH2b!uR%H!sREI2b!uR%I!sREJ2b!uR%J!sREK2b!xx%K!sREL2b1!s2$L!sREM2b!s2%M!sREN2u!tR%N!sREO2u!tR%O!sREP2u!s2%P!sR=i3Q2PO!~N$Q!sR$!s+$2CQ2KQ4UQ2!$aaQ!s/}!$3E0!&WS$4rftQ2Q!-Ty3S=l!$/x$!-TO$!-TC-!-T4$!$6sD!/Kh'!$-rS!-h8$!$TBR!s\$!$T?J=m!s=&!%a}~!%a}C1!yU$R3ms'pB113ReO6i3S3LT!}4%Sf0!#h^$2Gf]O2g01XBf=Q2qQ2<g01YcS=n!uy$ZfCO3O1S=oQ26g01ZAS=pQ2rQ2^O2O1S=qQ2zQ1SQ=nQ1RQ1ZQ!/KQ%3Q1Sg01Z^S=rQ29f>Q1OQ4!'?Y$S=sf0O!#D8$h!-~W]!#o}3cQ1=f1O2S=t!#Na+!#Fl?2!s+,3zQ3|O3!s'$S=uQ;zQ=u!#F}&!#Fe?!t]$!#WA$OQ1O!#F4%!ua&vQ=vO3!#DO$f0fiO!#@g$!-|bU!t0'2pQ34Q1ZO1S=wO2Q2qO3Q!-sH%!w&$!s<$1=Q!w@%?f0!wd0E!z|%!u1$Dg01[cf>Q4RQ!-uO$Q1Zf;!$-N%33Q1UQ;YQ1Zf0!yu&iS=x!$-m'f_O1Q=x!#qD1Z!sY%Q26!,~&$Q1AQ1I!-ei%`O2S=y!$-J6Q;\!$,N%;^!sb&Q=y!-jjI`f!$+j%f`O2O<S=z!$--3fEO2S={!te'!#rk,={O1S=|Q=yO3S=}!#rkB={Q=|!#rZ%=|O2!t{'3<!u&%zO<fAO4S=~Q=}!tS,3G!tV&`O2S>0!tO,IQ34Q>0O1S>1O3S>2!/EzCG!s[$!-k}$IO2Q>0Q>1!s7&>1O2O<fCO4S>3Q>2Q3F!-m>$>4!#]?%4hO2S>5!-k^+bO2S>6O1S>7!sI&34Q!s7%8O2S>9!sQ,IO2S>:O1S>;!sQ-:O1O2S><!-l7%eO2S>=!-l:/eO!#sI'Vfe!#s9+fe!#s6-3V!#s6'S>>Q4n!$+i2!/+K+Y!wD$R!s+$SQ3\O3S>?Q3_O3S>@Q!/DE8Q!$,0CQ!$,'9!$+&=!$'+Br!#YC+Q3x!$+#d~Q3rQ!$,n'S>A!$'wI|!#Wb3!$'wRS>B!$'z2<!xQ%Af1!x5$f!#x9$!#9N$!x3$C!~[%!/+=D!#S&$S>D!&y7$!/\V%O3S>E!yY&hO2fhf1f2f:!$'X]33f@O6!#|c&!/'r%g01]CS>F!s4$6O6Q=s!#Jy$2136Q=og01^_!#;S$2O6O5!#6X%=Q2qg01`?S>GQ1RQ=qQ=o!#?r$wQ29!/,O%!/,:&4PQ!/+f,!/+Q'!/+G,=pQ1lf!'==$S>H!$#?$>I!#?{%!t2%26Q>IO1S>JQ2<Q!#=<'DO3S>KO1S>LO3S>M!#8@%>JfUO3O3f>OFQ2KQ!#Db~!#Db_@Q=lO3Q!#At~!#AtL!#H3$!$QZ&!x-&fvfuft!x4%!#Eg%=sO2S>!%$j&>HO2S>O!&vx'!/d+-^O!/d+%_!#52$Pf!/_P1!x~2!/_P%OOfcQ2vfbQ2Xf>!#Gk+g01`^!tj;>NQ!tT$!t3K!z;$>f\fVfUQ>MQ=sQ>H!/Bs%4M!~G$8!#?-$]!#C<'Df<!/3t%4NO2S>QQ2|Q4M!#>G0!#;F$!#9{$>4Q>5Q>7Q>9Q>;Q><Q>=Q!#817!#878VQ3`O3!#7~:!/=d4=Y!/=U/4!/U+=4Q3d!#lC^vQ3y!#7{D!#7N-!t-P=bQ!/R5/4!#ePS!s+$!#eH/S>!#q~6!#tx%~!#7`$Sf4O2Q>CQ1@f7!$<Y%!&R~%Af6Q1lf3!/Dj,6f7O2S>T!#ue,lf!%3?%>U!#e2$>U!/LJD!#8j6!#dz5S>Vf!/'S&\!/'S$e!/'S,hf\f8f:fKfWfX!#dt&!#8{L!#8y$O2S>W!/Ke'!{p%1Af]Q!/K[:!{VLQ4DQ4Ef0f\fefW!/Gk^\Q1l!}-$]O2S>XO2eQ>QQ!u,%!}A[!};<!#w4%[O2S>YQ3_!}FO3d!}F03!/H%o4HQ!/]AF!}9-4K!|QVM!/UZ2>Sf3!|2&Af4!/FD%Q22f3!{J:!/Th7!/FG2hfe!z{$XO7!y/Yf6f5f0!#Nc$g01b@S>ZQ>J!#A&%>LO2S>[O2Q!$Y>,26!#?c%!'^<$!#?`%\O1S>]O!/<u$i!$Yw&VQ1=Q>KO2S>^!sj+Q>ZQ>]f0O2Q!sX,S>!$X$'fQ33!$WB$!s:,!/mZ%!sh0Q2f!$X@%S>`!ss0!#Ps3!s\1!#NC&!sa%aO2S>b!sd$!#Jy%=p!#Q7$Q>\O2S>c!s4&1lQ=!-Z}'>dO2S>eQ>cO3!#NBB>bQ>eg01bWS>f!sP$U!sV'=!#{K$c=S>gQ34!s%&=pg01c]S>hQ>]Q>c!#R7HQ>\Q>\!#OA&\O2O<S>iQ>aQ>dQ!tG:d@S>j!tG,!s@%!ue'!#bM$O2i3T1mpB013T!ws'kg01d`S>l!#T+,=z!#TB'OBOB!u1&>iO<!#3Z@g01eGS>mQ1lf!+9v$S>n!ym&o!#P$+!s:&!wj,!sK+pQ>n!#P5+Q2^Q>n!sO+>pQ2^!#P6&q!zy&f!zy/r!uj$RQ!/tJ%>s!#QD/!s9$t!#Q'&;!#`i%!#L8$0!#QG/;!#QG,u!#Wi%1O2S>v!t/,iO2S>w!t/0iO!$Fp/!sI%xfi!t6-i!t6/>x!t6-y!s[&jO2S>z!t6+Q1l!#{V&>{O2S>|!tA/Q>{!tB1!s7$S>}Q>{!vf->{!tE0}!tE-~!y:-!t5%?0O2S?1!sP$mf4!~<$!tA'!s5&!x#'!s5%S?2f4!vj/f4!sJ+?2!w,%O2Q=pf5!/UA$!#D%%!#?p3!#9u=aO2S?3!s:1_O2S?4!#DZ&T!s/&>?Q3^O3S?5O3O3!#:L'!s|8`O2S?6!#VU2=UO3S?7Q>Y!sf+S?8!si3!tH,!s^+VO3S?9!t1'[!#WF$?:!sl-;!sl&!s/+!su,!tU+U!s~3>YO3S?<!uM&=!uK<!sW+?6O3S?>!t$'7!v8'Y!si&?O3S?@!sl1!uW+!u`5=VQ>?!u9+A!sN'A!u94!t@+4Q?@!tu<!vW,V!vI,>!tb$B!vI-C!v@F!sg'?<Q?5O3S?D!xb>!v/5!wr+>Y!tX'\!vA&EO3S?F!st>!w3,3O3S?G!s=44O3S?H!tA33[Q!s}'!zYAbO2S?I!se'3!te$!uO;G!$;U$!uk;!sB'S?J!x&'C!x33!xm,!sJ+;!sA-!#Cr&!s$Q!#DH8!$<92!$<?,5O2S?Kf6!$fU,?L!s5/!#O/-df6!si66O2S?M!si1Nf6Q=Y!$<sH!$gFP!#m}@B!$5k,yO2S?O!#aI'!$=gA;zQ4B!#`{&?PO7!tOX?OQ3r!so,!tDG!tq+!#c9F!vJo5Q3{!/pX0|O2S?Q!#qO$?R!u:H?O!u:$!sS'!vU[R!#f>/S?S!tDG!$A3+!vXu!$=P88O6S?T!tjBQQ;zQ!$>F'!v0Z=`!#iH1!t_99O6S?UO7S?VO7S?W!yV~!yV9!yP&vO2S?X!yHH4B!yH$X!yHbX!v>2!tAE!yu-Y!yH~!yH1:O6S?Z!uBD;z!}@&=`!}5&[!v>a!$mF%^O2S?\Q3rQ!sw+S?]!t]G?\!|kN!sv@!#pX$!$G?+?!$Ji+?PO8S?_!$E{&!#_STi3U4__x!$5Y$Ui3V4__x!$6;$Vp!#_o,i3W4__p!$&s$W!#G3?!#HF&1f5O2Q<0!#H3'!#Gq%T!$v7$5!#H2%!#J9-!0n]$IO2S?`!sQ+6Q?`O3S?a!#J:'?`Q1BO2S?b!sI+1BO3S?c!sx,f8!sB&5!#I_/4!#r]$9O2O2S?d!#Lz/7O2S?e!s]&4f7!s]-7!#KS,!sj%3S?f!t<-<!sB&8Q1lf6!u:&g!#O~0?g!si+8!#O}'!#t2%7!ue,f7!$bn'?h!#b`\3U!s+$V!#bl-!s8$Wf!0kM$lfp!#Q?+Q=j!u|&pO2f3f9f5fpf7f1f2f4f6f8f:fBO?!#[-$i3X3z!$H2$3Xi3Y3H!s3&Yi3Z3z!$H5$3Zi3[3H!s3&[i3\3z!$H>$3\i3]3H!s3&]i3^3z!$EG%^i3_3H!s3&_pB!#v4Z>^g01eiS?i!zT$ZfDO3O6Q>[Q>FQ>KO1!#vX'>MO2g01fJS?j!#t7$Q>L!sS$!#bv;!$vx0fXO2S?k!$vu1?kO1S?l!$vu$?m!#ZCB?kQ?l!#Y3%?lO!$vu&<=O<fWO4Q?m!$v?'fYO2S?n!$vd-?nO1!$va0!-tl%?oO1S?p!sP-!&nC$?q!$%_+dO2S?rO1S?s!sN-r!sN%t!sN,KO2S?uO1S?v!sN-u!sN%wQ!#Y8$!$l]$S?x!yk%!|l+!s7'!#T4&!s7'S?yQ?x!|52x!#T9+y!|6,!#Y2$h!zq-1=Q>wQ>yQ!#Vz$<Lfm!$e/%AQ1Bfm!$sk0fo!$f]/!s+%Q<PQ<SQ<WQ<YQ<Lfb!sg/b!sg2d!sg8ZQ<\Q<]Q<_Q<`Q<bQ<cQ<eQ<jfg!$fM%!$i9%fh!$i6-fh!$el&1s!s2+!$i0,!s:&!$i,1fi!$eL$?zO2!vv$z!tb0Q<v!sH&!$i#1fj!s^&{!uT%?!#YT$!s^,y!sH&!$hy-fk!v+&!$hv-!s;'!$hs,fl!s9$fl!$hm0!s=&S?|eQ?|Q<jf{!v/2|!v/0|!v/-|!v/6|!v/8}!t3&}!v/&}!v/4}!v/8~!s^&~!v/&~!v/4~!v/4p+01@!v26!s>-!$l&01A!s<$!s0$!$l&3!sC&S@0eQ@0Q!$kZ3!$k~%S@1!uQ%@1!v?'!$kS0ft!sN&2!sN&!0:p&f2!$im%@!$im-Q=IfAQ=FO1Q<af5!sI&E!sI1LfF!sI&[f8!sI&K!sI1OfL!sI&R!#>J;1!#^]6!#^R'!#Xc'!#Wr/]!#T9'!#Us,!$jU2cO2S@3!sw4V!se+!t=+g0!zG$=g01g!#7#$tO2!#V_%!#XM0!t%&!'CO$!sB%!t1,!#[G&!#Xd->YO3S@4!#V;,3aO!$ko/!#sp@!#}m+cQ1=f7O2S@5O4f2Q?M!#V4-!sT05!#V9/8O2S@6f8!#Vm/!#tb,O!#tXD!s=9!$jpV4C!$jpW!#V:%!$CO$\!so&!$j`$sQ1=Q2`O2S@7!$jk,!#K?p!#J|B!#N-%!#Iu'@8!#Jq<!#J9B!sr&!#J9&S@9O7S@:!#J?D?^!$&tY!#Q9C!$kD'JO2S@;!#S6A;O6!#O_\!tY@!$Ka&;{O3S@<Q3rQ4!xa'Q4J!#MZa@7!zZ0!sr`!#Tg%!0DF'@=!sua!0Y]-PO2S@>Q=`O3!wa-!1,+%2S@?!u7g@?!$B90@@!su+!x%]=uQ4BO3S@AQ!%Ae'1xO2S@!#`[H!sl%@BQ?\!ur%!$QJ'!$CK$!s$1!$2sV3U!#R6$i3`4__x!$b,$`i3a4__x8!s4$a!#RR-!#:uA=4Q!$qX&!#@^%1!#@^'f8O2f7!#@N,!#P4$9!sO&2!$3;$1IO2S@C!#F}0@CO2S@D!sP+!#P716O2S@E!#>>'!t7$<!#H9%AQ1Of4!#PZ$!1:q%22f!$4z%!su$!#xt$Q=i!sS%Q1Pf;!#Rm$Q1Af:f;O2S@F!ss+!$U=%9!$U=,@Gf:O2!xH$!sJ'!#IA%@HQ@GO!$5LF!#R&_3`!s+$a!#R6-!$sx&1@!$sx$1C!%k1%L!#JM,!#CF$N!#CF%s!s3,!s_$p!&7p&MQ34!%D;+KO2O1f!&mC$fAfSf]fnfqftfup!%rl&GOC!z:$!$-}$m!s+$!$op$o!s+$!0`A$q!s8-!$pY$s!s8-!0`V$u!w?06!y7'IfF!w8-@HQ@IO2O2e!sZ$|!s+$}!s+$~pB!$rw+!s2$!#T'$!#TK$!$rk$!$qf$5!tD,36!t\-!$rC/!sD$!$r8/!s8$!#TX%p!#TQ7!$r06!s>$!$r#5!ud,=sQ>!ua$J!u]/=s!u]$!sM&@JQ2>!{;&_!sB,!$CD-!zt1b!v]&!'5f$S@LQ>\O2Q4A!{S%0Q@L!zl%!$[e%h>!t5&>XO2S@MQ1AQ4M!t8$!$9ZOoQ>qQ!$'^-gO2S@N!#\Y/!#[P'Q4of!#[m,fg!$%+-4o!$%++@O!$&K%hO2S@P!$:`21!#HA@6!#FF2!#zg-!#HS+`O3S@Q!#FK$S@R!#wG3@R!s7&!#F_A!$Ek$!s1$@6!#uc:!sE%5f5!$;u8O!#uNq!#CmH!#gk$@;!#gk$@SO!#gk_!#g`$!sl+Q@9!#g3i!#C-+!#?`ez!#?U2uO2S@T!t0g!sw&mO2S@UQ!0fg'@?Q!0sBj@T!v-$U!v-m@>Q@;!v-%!#AY'!wya{!#l-/!#M+H!#A}$!0j6-@?!0j6$!0j'/!#AJj!#AB$!#A:/!#3e>!#k$/1Q!#@R+!#@G'1!#@G+@!%Yi$Of2f6O2!%3G$Af:!#A:%!$Mp$@F!#?x+:!sK,9!#?S$!#7|,7!#?r+!sK%lQ1lf!&|0$!#[A/!#?Z|!#j^'j!#?D+fg!$FW,jfk!#?''fiO2O1f^f3flf4f<fQfYfZfbfeO@!we$O!#<=>!$M1EQ@J!$M2%!ut%eQ@MeO3!$M5&f:Q3:Q1:Q>N!&#=$1:Q>O!#:qQ!$O8,!$t<5!$t2-!|,9!#M8-!#MpD!#Io+8!$t=D>t!#sB&!y5$1!y5,!xw-!$t@$jfRO2!w:,!%du\!$PsX!#=07=VQ@Q!#<V'!$PnE?K!$[&/!0qq1dO!$PiZ=b!waB0!#O=+2~!%@}'!#:lg!$1e+!#8X_!#V2$0!#8Xo4B!#8X$!#T#K!#SR,!#S;I!0{;&3|!#az$!%mG-!#8&e!#7p8@f5!#{U$!x:$!$U1%!#7J$5O2f6!#6t+Pf4!4QY%>T!|y$!#70&5!|y,!#zy$!%dz+!#6n\2Mf0Q2!$U|-i!$h$%gO2fhfjf8f:fOf`fc!$^,Z!#5P~!#5P3!{dF!0z<W1D!#[Y%Q!14Q/|!#dT-!%'QDAQ2G!$LL$A!sx'Q?0!#673hf:!#67ZOgQ2!0yO&4Xfx!0y:/`!%'+&2S@VO!&@$,@!-<@&!$lA&!sA&@KO2flfkf!+%,%f`O2fifdfcf]Q>\!$sF/>]!$s>/EO3O1O3!$s5&]fVO3O3f?f0OGS@WQ!0yO7!,'r%@!%Y6$1!0yL~!0yLf4zfvQ4\!0[n5S@YQ!&B;$4_!0[>$Q1@Q!0[A7!0vu?!$rl$pQ1l!0hv%!#[A%Z!%9[4!se'!%9,6!$x0'@ZO1S@[!wp0W!wp0@[fhO3O!%9H3S@\O!%9C'!{9$!/%?e!s-$!0h&U!s-$Df0Q@XQ2|!s+$!0va=GO2S@]Q26fb!%0m0@]O1S@^!#U?%bO2O3S@_!$+jB@]Q@!%|P&@^O2!t#&Q3<!s,%!#8?$!%2uAbfb!%2u%b!0va%CO4Q@_!u2,4jQ>6!t|+4kQ>8O3S@`!0vJCjQ4k!tm&4kO2Q>6Q>8!$`w&8O2O<fEO4Q@`Q?pQ?qQ?sQ?tQ?vQ?wQ@NQ@OQ@P!sR$RQ!$os,^!$os$!#HE0^f8f<fMfYfZ!$os\!0tL~!0tLd4]!}r&!0lv34w!}mGq!}m/a!}m[aO1S@b!}m0V!}m1bfg!}m7!}j~!}jR!xS~!xS\!#7L$!0kj$!#7C-4}Q!#5E~!#5EP!vW~!vW\!|+%CQ2MQ51fwQ2Q!0gP9!0f{$!0fo-5!&]XIf!,4B[f!,4?Wf!,4<~!,4<w!y#~!y#Z!,=K,!0h3,!+,X$58Q!0g_I!0gM1!0gCL!0fn$!0fb-!0fS$!#7JBt!#7J-c!#7JZcO1S@d!#7J/Y!#7J0dfj!#7J~!#7J\!y_~!y_Y!0o%6i!#J;%e!#y8$NQ!0n~4uQ2<fZ!#LO$f!#LO/!'=o&!z?7F!zD2!tA'Of!'$v&!zV$!zS,!#L{%uO2f~!zX-yQ4\fx!&m#L@!/@9%@!/@9'T!&l|/!s5-!#JQ/r!sX%!{?Fu!{?/g!{?[gO1S@h!{?0Z!{?1hfk!{?~!{?\!{=~!{=J!{F;!0g9-Jp!,v:$!#6#'LQ!0a>I!0a+4!0`z62Q!0`z9!0`M$!0`A-!0`2$!#=2E!,9,[f!,9&Wf]!#=2~!#=2~!#=2~!#=28!z$HB!z$x!0g|;!z$U!#4n$w!#4n-i!#4nZiO1S@j!#4n/\!#4n0jfm!#4n~!#4nT!yT~!yTP!0oW6l!#<v%!,Yy$1QQ!0oT4xQ2<!~H%S@!,Ys/@!,Ys=!0JF-p!'^>,1Ofz!#<v,!#=?3f!1>=%B!zJ-|Q4\f{!#<yM!,Yg%@!0D%'W!#<y0W!#<y8u!sX%!{1Fx!{1/m!{1[mO1S@n!{10]!{11nfn!{1~!{1T!{/~!{/A!{AD!''s5f!,<e%@oO2S@pp!/Nv$!,Q,2f{Q2<!2/v%@qO2S@r!{G-!1PM&S@s!{J7Lp+!0[N5Q1Of!/J-'@t!{n8f{O2S@u!{i$!'JH/1@Q2Qf~!{SN!/VE%@!/VE'Zf0O3S@v!{V,!s8&w!{Y5x!s^$S@xQ!#>iH`!#>i[a!#>iWa!#>i~!#>i~!#>i~!#>i/!{o2!0p^,!0j$,!0pL$!0j$~!0j$G!#6UBz!#6U-y!#6UZyO1S@z!#6U/_!#6U0zfp!#6U~!#6UL!yC~!yCG!#64,!#5w,!0pE$@rQ!#5KI!#594!#5/94\!#5/9!#4Z$!#4N-!#4?B!yF%{!yF/{!yF[{O1S@|!yF0`!yF1|fq!yF~!yFL!yD~!yD8!y_M!0qd,!0R8,!#<X$63Q64!y_7Pp!0;b1!0QI4!0Q<92Qp+!0Q<:!0Pg$!0P[-!0PL$!#:{E!,@v[f!,@sWfe!#:{~!#:{~!#:{~!yt6!0ol,!0i+,!0oZ$5nQ5o!yt7!yj%!yg,Q!0hC4!0h9U!0gd$!0gX-!0gI$!#4XB}!#4X-}!#4XZ}O1S@~!#4X/b!#4X0~fs!#4X~!#4XD!y8~!y8>!0oS,!0~W,!0o>$5bQ5c!0nj6O!y=2Q!0}n4!0}d9!y8%!,Nq8!0}7$!0}'-!0|tB!y8%~!y8-A0!y8ZA0O1SA1!y80c!y80A1ft!y8~!y8D!y6~!y6/!yZV!0OX,!0Jo,!#:b%RQ6S!#3l6!#H1$p!051,!s8$!#:y,Q!0Iv9!#:b$!+B08!0II$!0I=-!0I'$!#:bE!,G4[fi!#:bWi!#:b~!#:b~!#:by!yk2!0lv,!0e{,!0la$6>Q6?!0l26Q!yY4!0e73!0e&U!0dU$!0dI-!0d:$!#4GAp+!14h&!#4J%2!#4JZ2O1SA3!#4J/e!#4J03fv!#4J~!#4J<!y&~!y&5!0l<6u!#]B$A4!#d+$ZQ!0l97BQ2<f!+:L$A5O!#e`,A!,$J&!0l36R!yj2!#]<'!yB%!#ec+!#;R-!sJ$!tB$!sB%!+B301F!z%&!+B3MA4!#]?$A4!#]?&!+8Z0f!+8W8f~!sX%!zhIB!zh/6!zh[6O1SA7!zh0f!zh17fw!zh~!zh<!zf~!{;b!0mC6{!{;&8O2SA!+>&$Q!-[V7HQ2<!0i4$SA:O2SA;!{A-:!#dy&A<!#<p6!0#0,p+!0XZ'!{D&!+}g'A=p!#=D0!{G,HO2SA>p+01!+|501!+|5%1!+|5MA8!{J&8!{J'ff0O3SA?!{M,!s8&@!{P4!|^%A8O4SAAQ!#>,H!,QB[f!,Q?Wfm!#>,~!#>,~!#>,p!#DiG!0mC$!#Di$!0mC5!#Di\!#6y$!#Dij!#6:'D!#6:-B!#6:ZBO1SAC!#6:/h!#6:0Cfy!#6:~!#6:4!xq~!xq+!0nb6x!#5V%D!#<1$]Q!0n_7EQ2<!#HK$SAE!#=k/!+}'&!0nY6Up!#4~6!#5M%G!#=k,!#>73!tB$!#>/%!yp1I!yp&!+ptMAD!#5G%D!#5G&!+fb0f!+f_;1B!s[%!zZIE!zZ/F!zZ[FO1SAG!zZ0i!zZ1Gfz!zZ~!zZ4!zXx!{6h!0oi,!0>/,!#=Q$79Q7:!#<z6!yT$!0$z-!0=C4!0=69!#<X$!0=68!0<a$!0<U-!0<C$!#;eEp!#;e[q!#;eWq!#;e~!#;e~!#;eg!yY2!0mh,!0gd,!0mV$!0gd$!0m,5!#CP,p+!0gd~N!#4$IG!#4$-H!#4$ZHO1SAI!#4$/k!#4$0If|!#4$~!#4$+!x`~!#I{,!#If,!0mF$A;QA<!0mF6!#I73!#Hz4!#Hm9!x`%!#Hm8!#H@$!#H4-!#GzB!x`+H!x`/J!x`[JO1SAK!x`0l!x`1Kf}!x`~!x`+!x^o!yEq!0;h,!07e,!#9Z%WQ7X!#9Z6!0763!06y4!06l9!#9Z$!06l8!06?$!063-!05y$!#9ZEt!#9Z[u!#9ZWu!#9Z~!#9Z~!#9Z^!yP2!0la,!0fY,!0lO$6tQ6u!0k~6!0f&3!0em4!0e`U!0e3$!0e#-!0dm$!#3oEJ!#3o-L!#3oZLO1SAM!#3o/n!#3o0Mp+01@!#3r~!#9Lg!xR2!0lB,!16-,!0l,$6\Q6]!0kV6!15W3!15B4!1559!xR%!1558!14`$!14T-!14BB!xR+K!xR/N!xR[NO1SAO!xR0o!xR1!u<$A!xR~!0k`~!0k`xH!#T,%PO2SAQp!/1L$!#b]6TQ2<!0gQ$SARO2SA!/V=,A!/V='AT!#:,6!/lK,p+!0Uu'!#T6%!0Jy'AUp!#:Y0!#T9+TO2SA!zY$]!zQ1X!#:O%W!#T<M!/V=%A!/V='r!#bK$!/V=,!s8&!/V=8Q!sa$SAYQ!#;BHx!#;B[y!#;BWy!#;B~!#;B~!#;BU!{K2!0k`,!0eH,!0kH$7CQ7D!0jq6!0dq3!0d\4!0dOU!0cz$!0cn-!0c\$!#5eEM!#5e-!%9nZAZO1SA!%9n0q!#5e0!ue$C!#5ex!xAl!0j{9B!#4f%\!#`3$fQ!0jx7NQ2<f!&=?$A]O!#am-!/Uj'!0jr5^!y+2!#4]/P!#am,!1Jc3!tB$!sB%W!yC1R!yC&Q!#4WM!,;g%A!/Uj'l!#am0l!#am;K!s[%!z,IN!z,/^!z,[^O1SA_!z,0r!z,1_p+01D!z,w!z']!s/t!z|2!0l&,!0&E,!#<L$8<Q8=!#;u6!0%n3!0%Y4!0%L&!yz0\!#;S%!0%L8!0$w$!0$k-!0$Y$!#:`E|!#:`[}!#:`W}!#:`~!#:`~!#:`L!#U<G!0i~$!#U<$!0i~5!#U<\!#4:$!#U<j!#3P'P!#3P-`!#3PZ`O1SAa!#3P/t!#3P0ap+01F!#3Pp!x0c!0kE9E!#:F%b!#8d$iQ!0kB7QQ2<!#X8$SAc!#:F/!/Wv&!0k<6ap!#GV6!#:F%S!#:F,!#:j3!tB$!#:b%!y21U!y2&T!#:FM!/Sv%A!/Sv&fo!#:F0o!#:F;N!s[%!ytIQ!yt/d!yt[dO1SAe!yt0u!yt1ep+01G!yto!yrT!s/}!zt2!0&=,!/~~,!#:>%SQ8!#O57!wT$!/l<-!/~74!/~&&!yr0`!#:>%!/~&8!/}U$!/}I-8!#MxIp+!0i`+!#:ASp+01B!#:DV!s_'!#:G~!#:G~!#:G@!y>2!0jE,!0e#,!0j0$!0e#$!0i_5!0e#~!0e#4!#3HES!#3H-f!#3HZfO1SAg!#3H/w!#3H0!{k$I!#3Hh!wwZ!#[5,!#Zu,!0ix$ASQAT!0ix6!#ZF3!#Z14!#Y|9!ww%!#Y|8!#YO$!#YC-!#Y1B!ww+T!ww/h!ww[hO1SAi!ww0x!ww1ip+01J!wwgQ2!#7Rl!s/b!y$2!0k?9!3g@%AjO2SAkp!,x;$!#a76`!,06%!%o4$AlO2SA!0k?,A!0k?'A!0k?6!/^W-p!0Vn+!#@;%b!sb+!sH$!#9W,!#@>+`O2SApp+01i!z<1d!#9M%c!#@AM!0k?%A!0k?'~!#a$$!0k?,!s8&!0k?8]!sa$SA!0k?ME!#:@^F!#:@ZF!#:@~!#:@~!#:@:!{<2!0k?,!0er,!0k&$7yQ7z!0jY6!0eC3!0e-4!0dy&!z$0!0dy@!0dL$!0d@-!0d-$!#5>EV!#5>-t!#5>ZtO1SAu!#5>/z!#5>0up+01L!#5>`!wfQ!0jr,!1E;,!0jZ$7MQ7N!0j'6!1Dd3!1DO4!1DB&!0ia/[!wf&!1DB8!1Cm$!1Ca-!1COB!wf+W!wf/v!wf[vO1SAw!wf0{!wf1!{$$M!wf_Q2!#9I~!s/P!xx2!0j5,!/qc,!#K1%pQ8q!#9+6!/q13!/pt4!/pg&!}`0h!#8b%g!#8bL8!,g8%8!,g8-Cf!,Ic2C!#R';a!sa%!#8_KI!#8_^J!#8_ZJ!#8_~!#8_~!#8_1!yt2!0hv,!0cJ,!0h^$8FQ8G!0h/6!0bs3!0b^4!0bQ&!0ge/!0bQ@!0a|$!0ap-!0a^$!#3nEY!#3n-x!#3nZxO1SAy!#3n/}!#3n0yp+01O!#3nX!wUH!0h99N!#EC%zO!~,$2Q!0h67ZQ2<f~!#E=${O!#^L-!31x&!0h06j!x@2!#E7/\!#^L,!1W53!tB$!sB%c!0h&0^!xW&]!#E1M!-v1%A!-v1&fx!#^L0x!#3G;W!s[%!yAIZ!yA/|!yA[|O1SA}!yA0~!yA1}p+01P!yAWQ2!#9f~!#9f4!s/>!z\2!0i@39;!zO%@!#Li8h!#Li%M!zR%~!zR0!2|f&!#:]68p!0WI6!zR&j!zR,!0&D4!tE$!sB%1!#:y0l!#:y%k!zR;!/nR&!#:X2G!z7<e!/o8$!#:XKM!#:X^N!#:XZN!#:X~!#:X~!#:X$!#ePG!0hg$!#eP$!0hg5!#ePM!0hg/!0dT@!#ePT!#44'\!#44,B!%5gZB0O1SB!%5g/p!$<W%!#47+B1p+01R!#47P!wG?!0j19Q!#:A$B!}O&5Q!0j-7]!~p&B!~p$B3!~p/B!0/$&!0j$6!0Jr,p!#X-+!~p&_!#:D,!#:h3!tE$!#:`%!0iz0a!xL&`!#:DLB2!#:D$B2!#:D&{!#:D0{!#33;Z!s[%!y6I]!y6/4!y6[4O1SB5!y63B!y615p+01S!y6OQ2!#:6~!#:6F!zZ;!0k;9`!zZ&6!zZ%D!#:L8l!zZ&Q!zZ%7!zZ07!#:L=!,X%$p!0Z31!zZ&n!#:L,!#:u,!zZ,l!|?&!#:L/20!#:L%o!zZN!1~T%B6!#NG,K!#:m3K!z`<i!sa%!#:mKQ!#:m^R!#:mZR!#:m~!#:m{!zg2!0k;,!0f^,!0j~$!0f^$!0jR5!0f^M!0j6/!0f^X!#4TE_!#4T-8!#4TZ8O1SB9!#4T2D!#4T0!zy$U!#4THQ!#l3?!#ks,!0jn$AmQA!0jn6!#kA4!#k+4!#jw&!0jn/d!w6&!#jw8!#jJ$!#j>-A!w6K!+8h-B:!w6[:O1SB;!w63!&]\0B;p+01V!w6GQ!#8\~!#8\^p+!0l8;!4G]%B<!#6z$H!#8_720!#8_%!4Gc$B=!#8_/=!#8_=@p!0Y-6!,{$%2!#8_,!#90,!#8_'20!sB%9!#8_04!,{$%3!#8_M<!#8_%<!#8_,O!#8_3O!#8_;m!sa%!#8_KU!#8_^V!#8_ZV!#8_~!#8_u!#4F-!0l8,!0gN,!0k{$8eQ8f!0kO6!#R<$p!0UO+!0f_4!0fR&!0k3/!0fR/!yY7!0f-&!y83A!y8<!0e|2!#4m?b!#4m->!#4mZ>O1SB?!#4m2G!#4m0?p+01X!#4m@!wL,!0l4,!1Ux,!0kt$84Q85!0kB63!wQ2Q!1U14!1T|&!0jx/g!wL&fQ!0jx9!1TX&1!wL2!s8+!0jJ3!1TX21!wL?c!wL/@!wL:1!wLC@O1SBA!wL3H!wL1Ap+01Y!wL?Q!#93~!#93b!0k_39f!#7A$L!#8~84!#8~%!4>U$BB!#8~/B!#8~=!~4$!0Yk3!#8~%6!#8~,!#9O,!#8~+4!sB%=!#8~08!#8~%7!#8~L9f!#8~$9f!#8~,S!~l4S!~l;21Q!/|X0!#8~BY!#8~^Z!#8~ZZ!#J_~!#J_vTQ!0kR0!0hJ,!0k:$8wQ8x!0j`6!#xZ2Q!0g[4!0gN&!0j>/!0gN/!0j>E8{!zB%>Q!0j-7f!|#&K!|#%C!|#0!-m`&!0j$66!u;2!|#/1h!|#-!#7--!|#'1!}d%1o!0iz0j!uR&iQ!0iz:!1Pp&5O3SBD!{b0F!0iI&!0i?3!1Ps25!#7&>g!#7&-E!#7&95!#7&BEO1SBF!#7&2L!#7&0Fp+01]!#7&<SBG!#7,~!#7,a!0jT:!&Hh%BHO2SBIp!/Gp$!#7:68!z9&!&Hq$BJO2SBK!z<-!%Y;'BL!#7@6!-LL,p!0U_+!#7@%!%Z['BMp!#7l0!#7C+8O2SBNp+02A!#7F0<!#7F%;!#7F1SBO!#II>H!#II%H!#7I,W!#7I3W!#7I;5!sa%!#7IK]!#7I^^!#7IZ^!#7ILSBP!s=&!#7L~!#7LA!'4D&!0jT,!0un&!0j32!s8+!0j%3!0ua24!#3H>!+_P-BQ!#3H94!#3HBQO1SBR!#3H2K!#3H0Rp+01\!#CL?1@QBDQBGQ!#3N~!#3N^!#3L+!#34+p!/6u&QBKQBL!0k>6!~]4!~H5!~;'!0k>/<!#9Z$!~;%!0k>-!~;$!zp~!zpLf!0k>99>!#D2%>!#3g,H!0k-3I!0k-&!0j|3gQ!0i>08!{+?!'Q],SBS!{+:8!{+CSO1SBT!{+3O!{+1!$Mb$!{+=!uU0J!0l+&!0kz3!1VW29!uU?k!uU/U!uU:9!uUCUO1SBV!uU3P!uU1Vp+01a!uU;!}N~!}Nk!-bp0!07j&!-bm%!0l85!-bmM!0kn+BWp+02@!}T&?Q!0kn:!t[,!#?9%!tU%!#>_5!tUN!#>=/!-dD=!-`p4!~}~!~}>!{s'L!0h?&!0h53kQ!0ff0<!{s?n!{s/X!{s:<!{sCXO1SBY!{s3S!{s1Yp+01d!{s<1@Q!0i63!1Q'2=!uA?o!uA/!%2G:=!uACZO1SB[!uA3T!uA1[p+01e!uA9!~4~!~4k!/3V0K!~9,!/3V$!/+t6!/3SM!0i&+B!~/$!3w%%2CQ!/-T:!t^,!~7&!tU%!~76!/5&u!/1_T!~7x!0eU3oQ!0d@0@!{b>!#n}%!{b&]!{b:@!{bC]O1SB^!{b3!'Mv0B^p+01h!{b:!u9+Ap+!1I<4A!u9?3!u9/_!u9:A!u9C_O1SB`!u93X!u91`p+01i!u97!}s~!}slTp!/_1,O!}x,!/_1+!0fv5!s[$Sp!/_-F!0fT+Bap+02!%~<%!/_1$!/Y@7!ta,!}v'VQ:!&f56!tUO!}v0!/`]=!/]7t!}vX!{]%Cp!}C%l!yx$Q2!0pG1D!{g?6!{g/b!{g:D!{gCbO1SBc!{g3[!{g1cp+01l!{g8!tz+E!tz?7!tz/!%,T:E!tzCdO1SBe!tz3!'%R0Bep+01!'%U5!}a~!}al<p!05T,!}f-!05W$p+!0dc:!05]M!0dA+B!~G$!%nb%2KQ!0/-:!td,!}d'!074~!0741!03i~!03i8!}d9!z_$G!{I?9!{I,!{F:H!{FB!sq+:!sq-1SBg!{X3!&rJ0Bgp+020!{X7!0bB~!0bB~2!3Bl%BhO2SBip+02d!{|&W!|%,!#gI/L!#gI$!0\Q$SBjO2SBk!#gI,!$V-&SBlp+!0bB=!{s$!0`R,!#gR/!3C%'Bmp!0LP6!tW$O2SB!sq$U!0bB0P!0bB$OQ!0bB:!u_,!|w&BkQBl!|w7!ts4!t^5!tQ'!|w0!&-D%2!3DTMB!2tW%Bh!#\9,k!#hz3k!#hz;I!sa%1!#hzI!0aZ'!#hzV22!#hzY!s_$!#yE~!#yEo!s-$1Q!0b7~!0b7h!0m50Vp!0aw+9sQ!0l[$!/Q$,!0aE0!0jfM!0`{/!0jf/!0`{-9wO3Q!0gC~!0gCH!uf$Q!0\/~!0\/_!0fr0Up!&B>&M!0dA$p+!0[==!wt-p!0dJA!0Zs/N!wy&MQ!0Zs:!td2f>!0ey~!0ey5!0bV~!0bV@!|$$Q!0WP~!0WPV!0_K0Tp!00s'!0_Q$p+!0V^=!0_ZM!0V</!0_Z/!0V<8!td6!0a4~!0a45!0]i~!0]i8!0Rq~!0RqJ!#Ji&!#I=,!#JiAp!#LO6!#Jr~!#Jr~!#Jr;!0Rq~!0RqG!0W&0!#<j$p+01J!0W&$p+!0R#:!w8-!w5$!0W0=!0Q]/!0W0/!0Q]7!taG!xu5!t^N!xu0!0Xh~!0XhC!0N:~!0N:>!0U`0!#=U$p+01I!0U`+!0MH8!w#-!v|$!0Uc=!0L~/!0Uc/!0L~8!taL!xg2!taN!xg0!0WF=!0S{|!0I[~!0I[5!0Ps0!#<o$p+01H!0Ps+!#<o2!0Hi$!vn-!vk$!0Ps=!0HG/!0Ps/!0HG8!taN!xV0!taN!xV0!0RV=!0O3t!0Dy~Q2MQ!#j_&!uI%!#j_Fp!#lBB!#jk~!#jkn!0Dy~!0HI1!#9e$p!#NF$!0HI&!0D/5!vI-!vF$!0HI=!0Ce/!0HI/!0Ce7!t^P!x-+!t^N!x-0!0J%~!0@Bw!0F|0!0=N/!0F|&!0?P5!v8-!v5$!0F|=!0?-/!0F|/!0?-8!t^Q!wu&!t^N!wu0!0H\=!0E9\!0;`m!0B40!#8+$p+01D!0B4+!0:n5!v#-!u|$!0B4=!0:L/!0B4/!0:L8!t^S5!t^R!wd0!0Cl=!0@FT!07%^!$/S&!t]%!$/SFp!$13u!$/\t!07%[!09b0!#b6,!09b%!0485!uZ-!uW$!09b=!05m/!09b/!05m7!t[~!t[$!w<-!0;?_!02DR!08=0!0/S-!08=$!0/S5!uI-!uF$!08==!010/!08=/!0107!t[~!t[&!w'+!09r=!06I<!0,VI!03G0!#^v,!03G%!0&e5!u8-!u5$!03G=!0+B/!03G/!0+B8!t[~!t['1!t[6!vr1!01J4!0$n:!$IC&!sq%!$IC6!sH6!t;2!$H9'fIQ!0$i4!29F0!0$T'!26s$!0$$5!}g-!ux$!26s=!0#d/!0&`/!0#d-BoQBo!#wI'!26U&IO3SBpQ!#w'-!s;&qQ1@Q!0#93!26[$SB!%39$@Q!/yg&!26/3!25b'JQ2>Q!25$2SBsO2SBtO2SBuO2SBv!/}d'Bo!/}d$BpQBv!/}d$BqQBu!/}d'Bt!/}d$BrQBsf5g01hXp!%B8$!/v5,;!-nI@p!/pJ&Q1!-nL+!s;%2SBw!-nOE!sh&QBw!/uwL<!s'$!+aL$!t;&O<SBx!/uc7aO2SBy!tz-!+dr,ByO1SBzQBwO3SB{!+b|BByQBz!+bk%BzO2!u5-!/uc$!u?$x!/sr$]O4SB|QB{!tb,;i!te+!v?%}!t[+;k!t^$}O1SB~O3SC0!/uICi!s[$!/u8$kO2QB}QB~!tl'~!/uI&_O4SC1QC0!/c[2=O1O2SC2O1SC!7]b%Q34Q!s7%4O2SC5!/c[/>O2SC6O1SC!-o5,!s7%8O2SC9!/c^/eO2SC:O1SC!-o8,C!-o8$C<!/c^+AO2SC!-o;/!s<&!v6'w!s6%3!%+K%A!s5$!,@F-;w!,@F+C>Q<!,'o$BQ>Df0Q!-i]&p+!0z`$C?!s0$!/nC&V!-ii];_p+01\O6!tX&!0/0&e!|S$O1Q>G!x'$e!$2L/!$^,$3!0/b-!sN8aO3SC@O3SCA!0/{+!uf%T!$3b+=!$<x,CB!-O:%h!}w&>Z!$&o%1=QC@O2SCCO!-QU'=!7?d%Q!s]+i!-Pc+By!0%#%!sR,!st%f!%W~$!sZ5!{n+!sY4Q>`!sZ4!-Q%5!sW-2f!sv&=!-Q/&C!x%$EO1SCF!so$!sY&=pQ2^!-Q%+!#4''=O2SC!12r'CHO2SCI!s_%38Q!$/t%!|X&!#3i,!s9,!,fA$j@!s9%f1f0O3O!6ih$E!sS&CFQCIQ3!#4^,!u:%34!sy0!s1-U!-yR&!w?$!#7m%FQCEQCI!-Q'7Q!-RG0Q>h!v=$^Q<=QCDQCH!s\:!-Q\,>kQ>l!vm-CG!#6dL!0$w$!#6d+=O2O<SCJ!-Qq/O<QCBQC!7Bz&CBO2!#7+7bO2SCK!tX,!#7+-CKO1SCLQCGO3SCM!#5OBCKQCL!t>'L!#7+'=!#7+'!u_$J!0'x'QCM!t_,C2Q;m!tK+C4Q;oO3SCN!tCD2QC4!tC'4O2Q;mQ;o!#6}&o!#6l&`O4QCNQ<AQ<CQ<EQ<FQ<HQ<I!,zP$p+!0gT&SCO!}l$!#5O+!s7'!{@+!s7&SCPQCO!#5V+Q2^QCO!sO+CPQ!,zS0p+!0r$&!sv&=!#6k+D!t?+C?!wE'6!#5t-!#SS$!#6k0D!#6k-CQ!#6k'!sa,E!t5%>|Q>~Q!-R7&Q2^f0O2SCR!uZ,!s9%!}s/!sI%S!u:&!tC%f0!v$/CS!$7o$O2SCT!s[&1O2SCU!-RF>!,QI2!,Q@,>!-MP<!-Lg+T!,r:%!-IN$CV!sP&!s/5!t16U!-MB$CW!t4:!-M54=TQ!-Lz?!sX9E!sX>!-O%43[Q!-T`?!vA/!,sm$!ur&X!ui'X!te6?E!su4CW!,Te3!s$7!-L&M?K!,Te-SCY!s5/!-Kx05!,to3!-K^~!-K^9?\Q3{Q!-AWI!-J5%!-<n+!-AW]!sl+!tAH!-Br+O!,ps[!,CeX!-?Z%!-JeD!-J8CX!-J8S!-G\~!-G\3?[!xx$!,w$'CZQ@8O7Q!,w'/!-AH+!,BV_B012Np!-A$@!#70-!-az'!#6n$!#6}+4!#6},f0!-?w$!#9/&f6!s>&5Q?`!sZ'?bQ=j!sJ$!-@2-@C!sn/4!,Te6!t8$3SC[O!,Th&!t&%f6!,o1&!,Cb^!s+$!-?++!->r&p+02KO!/zU&@CO2f3!#hT$K!-?%-!#O%$=!#J=+3Z!s+$[!s+$\!s+$]p!,STW!#Ja'By!t4%6QCCQ!-><&!#It%!->2%=QCAO2Q?j!sC$eQC@!sA%T!s6$GQ2d!sG%!#>:'<!#J1-\O3!0LH&aO1f0!s`+;DQC\!#KM%=QCB!st$!#W0&L!$O;4f0!$O'?!0p0'MQ2>Q!0oN2!s0$D!0Ry+K!$PC5CB!t/@!0hF'LQ2>Q!0gd-SC]O2f3Q!0R<$C]!$Y>%26QCBO1SC^p+023O3SC_!0RR1QC_O2SC`Q!0`q,!0Ue9;FQC_!$Z07UQ2fQ<:QC!{Q$!0Ra,9!-x/2!0S$+!-w4$!$[j->!w{/aO1SCbO2!sj0!-wL7!$S9$CbO2SCc!sU$!#C\-Q1l!#M5+CaO2SCd!#A~$e!sG14Q;8O1SCf!sD%gO!-wMCCcQCe!#KDJ!#Kz+bQCd!-wGICaQC!76F%!u2$O<SChOBQ;9QCg!tHT;8QC!0O4&!u]$B!#Kk7cO2SCi!#Jn%>!#Kk1iO1SCj!#Ft+>O2SCkO3SCl!vMDiQCj!tM'j!#Kx'>O!#Kx&!s0$!#NVJ!s'%!#NV+>!v<%m!#[6,nQCl!uV,<@QC!,B'+<BQC8O3SCo!0AUC@Q<!#O?&<BO2QC6QC!,B'&C8!#Lb&aO4SCpQCo!#\P2?!#[4$qO1SC!0Qo,C!0Qo$Cs!#\M/@O2SCtO1SCu!sQ-!4d3$CvQ3FQ:k!-Je-:kO!79|-p!&83$SCw!sK/CwO!7:#'!{T,9!2kc$CxO!-U#0C!-IB+!|C&xO2SCyQC!-Ik-Cx!#M#/y!#M#1!t5,:!%Wu%!zZ$!#Oe&!1Xy$SCz!#Oe2z!#Oe2!s7%SC{QCz!#Oe1z!tM,{!#Oe5G!#Oe0>sQ>uQ!-|I,!tq%!#N9$|!uz3|!uz3|O2SC}QC|!uz/|!uz0}!uz8f!ut+!#Q7'LO!0E\3L!t>1!s9&SC~!s0%!#QA/L!tD0~!#QA5M!t?$!-{BJ?>Q??!#L~:6Q?=!sB=!#M}:?<Q?EO3SD0!#N&>!-C0,=W!sM=9Q?B!#NF&D1!sE&!s/+!#Ny-!ty=H!uY@!#O/+!-|4,D!sP'D!#P4<?7Q!uY%!tD;!v?2>Y!#Rt$D!v4>!-z},!sM?!u++H!tQ@3!ux-:O3SD4!uV+5!uV'5!s\4G!vr-?!tRF9!#V#/D6!t$'!s/4!wt09!sW+7!sN'!s/8!-xen!#Rv/6Q?NO4SD8!#Sq+!s@+=YO4SD9!-xY9!sg,K!-x?~!-x?8!-ts,?\!-H@&:O2SD!xP$;!#R]M!sS+!#SxYD;Q!-nQ/!0a4H!-+tQ!-t'AD:Q;zQ?Q!#V:aQ!u@0SD<!tDG!sV-=!upuC!-pSBQ!-LU/O7SD>!vd<U!srH!#TS'D?!uFu!{=U12Q1!52H$D@O3SDA!{BH!-2v$!sS+!{B[A!{B1!-v@H!syA@!zi0!#XK5!-,%d!-G1C!#@w-!#@1$5O2SD!-p;+0QD!0^7,QD!0^5%!0iO%!#XP$7!sR&6!-rs$!sQ%!09H$2Q!-r3-Q1CQ?`!#Be$!-rn%!-Gz'6!#C=+!tc56O2SDC!tc+4QD!-HD-DC!t9&!-r0$!sJ%7f8O3Q!-q8rf0!#EH%!#E-$!5?j&Q?ef5f7Q!-,L$!$}E'4O1O2O1!sP$f9f3!-qA+!#JD$>p!#YB+X!s+$Yp!#YNU!-C;:!#YT3<:p+022O6QC`Q?iQ1RQ!#Ud'!/V?%!#|p>bO3SDDO3SDE!#}s+!#W&+!%#n?f0O4!#W/%Cb!v:%3!#V=2!zj$hQ4VQ1S!%2U%1e!%$[/DDO4SDFO3SDGQ1S!xY$!sQ'Cb!sQ0!u//cO3SDHO4O3f0!#~Q&SDI!ug$!se'>g!#~Z&RQDFO2SDJO2SDKQDFO3QDIg01j^SD!#Yx&!tB&^O2!s1&DKO2QDF!s%$LQ1U!sN%!y|%SDM!sL%O1SDNQDNQC^QDKQ3:Q1UQDM!sL%QDNO2!/Qs/DDO2SDOQ!#Xu'Cb!tv%f0O2!#XX&SDP!#Yn+CK!$$6$!s:,!#~v+!sk3!$#n$!#YF@!sR+!$#i'>!$#i&DQO2SDR!#y0+d!$#d2Ck!$#W&DSO2SDTO!#Y=DbQCdQChQDRQDT!#~BSDQQDS!#~BP>O1QCkQCm!#}[3nQClQ!#Tu$CrQCsQCuQ!#S~$!#Sf'gO2SDUO1SDV!#Si+D!&AA$DW!#OL+CO2SDX!#5/%<!-nP'K!sB%!#4x%<!#W6'K!$16+DYQCQQ!#yB1CRQCTQC!uT$!#SN'!2~;$SDZ!#SN1!s7'1!#SN&!s7&SD[QDZ!#SN0DZ!sO+D[!#SN5J!#SN;!#PoKIQ?H!#Ib'\!#IP&!s/O!#L?59!/G&$D]!#Kd:!/Em'!#NE63\O3O3SD!/F-=IQ!#MC'!tT@!s/$3[Q!/Lb$!sXF!/M3=!/Hp+V!#N8%SD_!uUB4Q!/KX-D`!vZ'`!tR=4!t[-D!t4%a!t`C!ve,V!#}>A6QD!/IC'Db!t]'b!t]?D]!v1E!tO/!xi%c!s[OUQ!sV%!wgD6QDa!uS?!#W4'!yH7!/hG4!s$Q!#Ql7!#QW$!->s-!#~V-L!/i$/6QD9!#QG~!#QG;!#FT+!#Q-E!#NlED<!#P\`!#Ly=]Q!#LL~!#LL7!$%D$D:!vB'@9!#K\Z:!$$rM!#Lw%!tD'!#O8~!#O8A!-o|+5!#;p$d!-ZM$De!u?H!#St$!sS+!vZ[e!#O80!#Tbv!#WTCdQ!/LY1?V!#Op~!#OpI!8}B+f0f3!#O9,3!#Oc4!sX$lf!%h<$SDf!$$p0Df!#?F1fO2Q!$$k%!$&X-!/A5+3Q!$&X/7!sv/3!/Br$O!#P02!-VS%SD!/B?-D!/B\-D!-en-f8!#jE+!#Qw$:!s?'f6!tJ-6!sZ$f;!#OG$!#PWu!tB$9!t[$!#ll+NO2f7f9f3!s3$f5!/Ba-!$AF$!#PDi!#P>ECK!$Cw$6QDO!$&l/bO3O6QDJg01k;!s=$!#N]'O6O!#ug$SQDFO2O8QDGg01kZ!#O5%DF!#Pz$!#O<-EO4SDhg01m:!s<,1eQDDO5!$'#%!#N0+Q2<QDDO1O3QDhO3SDieQDi!#PD/Cb!sK$H!#zN$S!$&h-!#Q[3!0JS'!$#d-?!#Ff+!#Tm$!$=~$!#Qd5f3!uA0!#S>'DHO3O4!0<K,!$,J$bO1f1!1AN&Q;7f0O6i3b2EL!sM$bi3c2E!wY$3cO4!s$KQ4\Q!1An5!$Xz$!$WQ$C3QC5QC7QC9QC;QC<QC=Q!$U3'!1??b!t8/!#|S+>!/G;-<?!~8$SDj!#|SC>Q<?!#|S&?O!/G3-!#WR$4QDj!#|H'!wd%2SD!#{R/D!#{R$!#Nv-DVQDWQDXQ!#Mi'!19S$!11@%!sa$!s6$!/C}$=8!~=/!/DW1p!$2u$!s^0<!1:34>!-cX5!/D`<fQ<iQ<kQ<qQ<sQ<uQ<wQ<xQ<zQ<{Q<}Q<~Q!13H-!12J%!1/H-IQ!1/H1I!/>q'!/$[-!1/>$!12>%!/B--!11~$CQ=:!u/0!1/1%!11~&!1/13!11i$SDl!v,%DlQ1!1/14!1262!to%!11q$Q!/B,2!s>'!1/11M!-~-&2M!/B,3!sC&SDmeQDm!vB&\!vB5]!vB3]!vB+<!vB4]!vB6=!vB&=!vB7^!vB;!11R$SDn!vB&n!vB7_!vB8`!vB:`!sT2=Cp+02a!v85!11S%DoeQDo!/E?42!/Ld$SDp!uP%Dp!v0+!11l3U!sQ&q!sQ&q!sQ+!11N+=HQ=IQ!10},=KQ=LQ!10Y,=NQ=OQ!105:!#V3'=QQD]!/D&+?4Q=UO3Q!1/5B!s+%f!-z7/!$M'83QCYO4!$LQ'=!$Lu1O!-ec]!1-QF!1+BD!1&SD!0BM\aQ?T!tr-!1$y+!$G\g!#E=8@f5Q=dO2Q!1$a76!1$a1=hQ!-]y$!%|7%1N!-sU$C!/5O%Q?c!#6X-!s+>!$FXIf!1$H&a!1$H1!}>$ap+02m!1$M/?p!%+}&W!$FW-!/2d`!s+$vQ=k!/2@$w!s+$x!s+$y!s+$!0~}%!s+${!s+$!/2di!0~/<!sD$!/2j9!/2^ZO3!0zs%<!s+$!0}Q'!0zy>!0}JD!s+$?!sLH@!sLH!0}5~!0}59!s+$B!sLHC!sLHD!sLHE!sLHF!sLHG!sLHH!sLHI!sLHJ!sLHK!sLHL!sLHM!sLHN!sLHO!sLH!0|3=!|t$!0|,3@WQ2!%ELQ!s/}!%-\0!0|,%[fuQ2Q!8b:3O3Q!-^dW!+IM'!'/P&!%{nS!8FL'!+IMPW!%{h~!%{ht1!yI$!0{x'd3SRC!yY$di3e3GE!/x8$ef0O1n2002!#4v%102!z8$!s'$!sV$MpB2121i3f5AEFd!1+G$fi3g5AEFc!s5%gi3h4HPB'!s4$hi3i4HPE!s4%ii3j4HPS!s4%ji3k3MI!s]%ki3l3PB!s3%li3m3ST!s3%mi3n3y1!uF$3ni3o2m!s?%oi3p4FBCF!s4$pi3q4CLE!$`S$qi3r3!s3'ri3s3SPR!s3$si3t7Econfig!s7$ti3u6!s6-ui3v2R!/{l$vi3w2R!12#$wi3x2R!vJ%xi3y2R!ta%yi3z2R!ta%zi3{2AL!s2${i3|3HPB!s3$|i3}3HPE!s3$}i3~4SP1!~F%~i402LOpB0140i412C!sL$41i424AB47!s4$2i433SA!st$43i444Eusp!s4$4i453!s3'5i464LEXT!s4$6i473ext!s3$7i482el!s2$8i492L!tO$49i4:2L0!s2$:i4;3CAP!s3$;i4<2LC!s2$<i4=3FB!s3%=i4>2lo!s2$>i4?2!tf&?i4@7conten!tA%@i4A1!v,$4Ai4B3ca!tt%Bi4C1A!s1$Ci4D2fc!s2$Di4E2F!wn$4!$~h$Y!s+$Z!s+$[!s+$\i4F3s1!w6$4Fi4G2s9!s2$Gi4H2s8!s2$Hi4I2s!vX%Ii4J2s!x>$4Ji4K2s!x>$4Ki4L2s!x>$4Li4M2!9Q%$4!#FT$]!s+$^!s+$_!s+$`!s+$e!s+$f!s+$gi4N2g!uH%Ni4O2!wJ&Oo").
Qed.

  (**               (P_S01_T split): the proof after EXT (          's /           's text, l.183-301 of         ) as a
      Section lemma; its first sentence restores the proof's four set-names. Same generator and naming as frag_T_ext. *)
  Lemma frag_T_tail :
    forall (ra : word)
      (sp : word)
      (gp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (st : PState)
      (LB : list block)
      (p : bptr)
      (A : Z)
      (cap : Z)
      (L : Z)
      (content : list Z)
      (AB : Z)
      (lo : Z)
      (errv : word)
      (bitmap : Z)
      (HP : RHEAP st LB m)
      (INB : In (p, A, cap) LB)
      (FBC : Forall (fun c : Z => 0 <= c < 256) content)
      (LC : zlength content <= cap)
      (CAP : cap <= 2 ^ 26)
      (L0 : 0 <= L)
      (L6 : 6 + L <= zlength content)
      (EBM : bitmap = hdr_bitmap L content)
      (AEFa : rw_cells psegs m AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (AEFb : rw_cells psegs m (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 bitmap); C4 Startup_kit.z64])
      (p1 : list byte)
      (p2 : list byte)
      (LP1 : length p1 = 3%nat)
      (LP2 : length p2 = 3%nat)
      (STC : rw_cells psegs m AddrP.d_dsl_alloc_armed [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)])
      (AUX : rauxv_ok m AB)
      (usp : Z)
      (Eusp : usp = bv_unsigned sp)
      (SAB : usp <= AB)
      (AB47 : AB <= 2 ^ 47)
      (CE : ATOP <= lo)
      (LO : lo <= usp - (1344 + 65536))
      (ERR : rw_cells psegs m (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (UP : stdout_ptr_cells m)
      (UR : prelro_cells0 m)
      (FRM : frm0 fc)
      (SO : stdout_file m (ps_so st))
      (SP16 : usp mod 16 = 0)
      (HPE : AddrP.d_allocinj_ext = AddrP.d_allocinj_ext)
      (HPB : AddrP.d_allocinj_armed = AddrP.d_allocinj_armed)
      (AL : 140735332483072 <= ATOP)
      (R1 : 0 < A)
      (R2 : A mod 16 = 0)
      (R3 : 0 <= cap)
      (R4 : A + cap <= ATOP)
      (R5 : A + cap <= 65536 \/ AddrP.img_hi <= A)
      (config : list Z)
      (Econfig : config = hdr_config L content)
      (payload : list Z)
      (Epayload : payload = hdr_payload L content)
      (c0 : Z)
      (Ec0 : c0 = nth 0 config 0)
      (SPR : 0 <= usp < 2 ^ 64)
      (LEN : length (zbytes content) = length content)
      (CLEN : length config = Z.to_nat L)
      (PLEN : zlength payload = zlength content - 6 - L)
      (FBCF : Forall (fun b : Z => 0 <= b < 256) config)
      (FBP : Forall (fun b : Z => 0 <= b < 256) payload)
      (C0R : 0 <= c0 < 256)
      (CFGB : bytes_at psegs m (A + 2) (to_bytes config))
      (PAYB : bytes_at psegs m (A + 6 + L) (to_bytes payload))
      (m1 : mem)
      (scr : list byte)
      (zs : list Z)
      (hn : Z)
      (pr : Z)
      (line : list byte)
      (vjunk : list byte)
      (loc : list byte)
      (y12 : word)
      (ZL : length zs = 23%nat)
      (SC : rw_cells psegs m1 (usp - 1328) [CB 80 scr])
      (BD : rw_cells psegs m1 (usp - 1328 + 80) (band_of (t0_band zs (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config)))))
      (HN : rw_cells psegs m1 (usp - 1328 + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)])
      (LN : rw_cells psegs m1 (usp - 1328 + 280) [CB 240 line])
      (VJ : rw_cells psegs m1 (usp - 1328 + 520) [CB 648 vjunk])
      (LOC : rw_cells psegs m1 (usp - 1328 + 1168) [CB 56 loc])
      (SV : rw_cells psegs m1 (usp - 1328 + 1224) (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MU1 : munch [(usp - 1328, usp)] m m1)
      (WM1 : wmono psegs m m1)
      (HPS' : PDSL_STATICS = AddrP.d_dsl_alloc_armed)
      (HPE' : PAEF_EXT = AddrP.d_allocinj_ext)
      (HPB' : PAEF_BLOCK = AddrP.d_allocinj_armed)
      (T1f : forall (A1 : Z) (cs : list cell), rw_cells psegs m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1328 \/ usp <= A1 -> rw_cells psegs m1 A1 cs)
      (EXT : evt psegs (fun ms2 : machine_state => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem), ms2 = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3' t4' t5' t6') FR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) fc None m2 (seg_rom psegs) /\ munch [(usp - 1328 - ALLOCINJ_EXTEND_DEPTH, usp - 1328); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 /\ wmono psegs m1 m2 /\ mem_inv psegs m2 /\ stk psegs m2 lo (usp - 1328) /\ rw_cells psegs m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))] /\ exists rest : list byte, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegs m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]) (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None m1 (seg_rom psegs))),
    evt psegs (fun ms' : machine_state => exists (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (s : pslots), ms' = MS (hregsP {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} 0 x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31) FR' (Z_to_bv 64 P_REPEAT_HEAD) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RepHeadP {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} (init_dstate (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) bitmap config payload) st m' /\ spriv {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} s {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m' /\ slots_inv {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + c0 mod 4; k_terse := Z.testbit c0 2; k_step_max := 1024 ≪ (2 * ((c0 / 8) mod 4)) |} s /\ flags_slots s false /\ spctx_ok {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + c0 mod 4; k_terse := Z.testbit c0 2; k_step_max := 1024 ≪ (2 * ((c0 / 8) mod 4)) |} /\ presP {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} (winF {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |}) m m') (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 AddrP.tp_val) t0 t1 t2 (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None m1 (seg_rom psegs)).
  Proof.
    intros ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB p A cap L content AB lo errv bitmap HP INB FBC LC CAP L0 L6 EBM AEFa AEFb p1 p2 LP1 LP2 STC AUX usp Eusp SAB AB47 CE LO ERR UP UR FRM SO SP16 HPE HPB AL R1 R2 R3 R4 R5 config Econfig payload Epayload c0 Ec0 SPR LEN CLEN PLEN FBCF FBP C0R CFGB PAYB m1 scr zs hn pr line vjunk loc y12 ZL SC BD HN LN VJ LOC SV MU1 WM1 HPS' HPE' HPB' T1f EXT.
    subst c0 payload config usp. set (usp := bv_unsigned sp) in *. set (config := hdr_config L content) in *. set (payload := hdr_payload L content) in *. set (c0 := nth 0 config 0) in *.
    eapply evt_cut; [exact EXT|]. cbv beta. clear EXT.
    intros ms2 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & (rest & LR2 & EX2)).
    unfold ALLOCINJ_EXTEND_DEPTH in MU2.
    assert (T2f : forall A1 cs, rw_cells psegs m1 A1 cs ->
              disjoint_from [(usp - 1328 - 16, usp - 1328); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegs m2 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D]. }
    assert (EC0 : t0_c0 L (to_bytes config) = c0).
    { unfold t0_c0, c0. destruct (Z.eqb_spec L 0) as [L00|L00].
      - rewrite nth_overflow by (rewrite CLEN; lia). reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn. reflexivity. }
    rewrite EC0.
    assert (ESEED : t0_seed L (to_bytes config) = seed_of (nth 1 config 0)).
    { unfold t0_seed, seed_of, P_RNG_XOR. destruct (Z.ltb_spec L 2) as [L2|L2].
      - rewrite nth_overflow by (rewrite CLEN; lia). rewrite Z.lxor_0_r. cbn. reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn [Z.ltb Z.to_nat Pos.to_nat].
        assert (B1 : 0 <= nth 1 config 0 < 256) by (exact (proj1 (Forall_forall _ _) FBCF _ (@nth_In _ 1 config 0 ltac:(rewrite CLEN; lia)))).
        rewrite Z.lxor_comm. destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 1 config 0)) 0) as [E0|NE]; [| reflexivity].
        exfalso. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0. lia. }
    assert (BD2 : rw_cells psegs m2 (usp - 1328 + 80) (band_of (t0_band zs (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config))))).
    { apply (T2f _ _ BD). unfold band_of. cbn. pose proof ATOP_lo as AL0. unfold PTARGET_RUN_STACK in *. lia. }   (*            Orig r4: the run constant and the statics values for lia *)
    assert (STC2 : rw_cells psegs m2 PDSL_STATICS [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { apply (T2f _ _ ltac:(apply (T1f _ _ STC); cbn; pose proof ATOP_lo; unfold PTARGET_RUN_STACK in *; assert (PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity; lia)). cbn. assert (PAEF_EXT = AddrP.d_allocinj_ext) by reflexivity. assert (PAEF_BLOCK = AddrP.d_allocinj_armed) by reflexivity. lia. }
    assert (UP2 : stdout_ptr_cells m2).
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in UP |- *. destruct UP as [Ua Ub].
      split; [apply (T2f _ _ ltac:(apply (T1f _ _ Ua); cbn; lia)); cbn; lia| apply (T2f _ _ ltac:(apply (T1f _ _ Ub); cbn; lia)); cbn; lia]. }
    assert (HN2 : rw_cells psegs m2 (usp - 1328 + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)]) by (apply (T2f _ _ HN); cbn; lia).
    change (addr! (AddrP.f_target_run + 0xa0)) with P_T1_ENTRY.
    eapply (tr_T1 _ (usp - 1328) c0 (A + 2) L hn pr _ 1 0 0 0 0 0 p1 p2 (repeat (Z_to_bv 8 0) 48) m2 FR fc);
      [lia| lia| clear - SP16; Z.div_mod_to_equations; lia| exact C0R| lia| lia| lia| lia| exact LP1| exact LP2| apply repeat_length| exact BD2| exact HN2| unfold statics_cells, wz; unfold wz in STC2; exact STC2| exact UP2| exact MI2|].
    intros m3 y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 BD3 HN3 STC3 UP3 MU3 WM3 MI3. apply evt_done. unfold PDSL_STATICS in MU3, STC3.
    assert (T3f : forall A1 cs, rw_cells psegs m2 A1 cs -> disjoint_from [(usp - 1328 + 80, usp - 1328 + 280); (PDSL_STATICS, PDSL_STATICS + 8)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegs m3 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| exact D]. }
    (* the heap predicate across the three footprints *)
    assert (HP1 : RHEAP st LB m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia| constructor]. }
    assert (HP2 : RHEAP st LB m2).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU2| exact WM2|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    assert (HP3 : RHEAP st LB m3).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    (* the band after T1 is the spine's PCONSTS over [t_pconst] *)
    assert (EK : t1_k c0 (A + 2) L (t0_band zs (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config))) = t_pconst A L content config).
    { unfold t1_k, t0_band, t_pconst. cbn [nth]. rewrite ESEED. reflexivity. }
    rewrite EK in BD3.
    unfold hregsP, lregsP, plregs, wz. cbn [ac_sp ac_gp ac_cfg ac_pay ac_lo ac_ab ac_buf ac_lb ac_k]. rewrite (MState.Z_to_bv_bv_unsigned gp).
    apply (proj1 (rw_cells_app psegs m3 (usp - 1328 + 264) [C8 (Z_to_bv 64 hn)] [C8 (Z_to_bv 64 P_FNV_PRIME)])) in HN3.
    destruct HN3 as [HN3 PR3]. cbn [cells_size csize] in PR3. replace (usp - 1328 + 264 + Z.of_nat 8) with (usp - 1328 + 272) in PR3 by lia.
    eexists (Z_to_bv 64 P_T1_ENTRY), y5, y6, y7, (Z_to_bv 64 (Z.land c0 3)), y11, y12', y13', y14, y15, y16, y17,
            s3, u3, u4, u5, u6, FR, fc, m3, (PSL 0 (nth 17 (t0_band zs (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config))) 0)).
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { (* RepHeadP *)
      split; [| split; [| split]].
      - exists [CB 648 vjunk]. split; [| reflexivity].
        apply (T3f _ _ ltac:(apply (T2f _ _ VJ); cbn; lia)). cbn. lia.
      - exists 0, 1, p1, p2. cbn [Z.eqb] in STC3. repeat (split; [first [lia| assumption]|]). unfold PDSL_STATICS. exact STC3.
      - exact HP3.
      - exists errv. cbn [d_sched32 d_alloc_n d_cfg d_prog init_dstate fresh_dstate dtD_limits dtD_init zlib_targetDP zlib_targetD].
        unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT, RERRNO, RATP.
        split. { split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFa); cbn; lia)); cbn; lia)); cbn; lia|].
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFb); cbn; lia)); cbn; lia)); cbn; lia|].
                 split; [apply (T3f _ _ LC2); cbn; lia|].
                 exists rest. split; [exact LR2|]. apply (T3f _ _ EX2);
                   lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
                     let s := eval lazy in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with s end;
                   cbn; lia. }   (*                  the cell size is computed once (lazy), not by cbn over unary 4096 *)
        split. { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ F1); cbn; lia)); cbn; lia)); cbn; lia|]. split; [exact F2|].
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ F3); cbn; lia)); cbn; lia)); cbn; lia| auto]. }
        assert (TB : forall A1 bs, bytes_at psegs m A1 bs -> A <= A1 -> A1 + Z.of_nat (length bs) <= A + cap -> bytes_at psegs m3 A1 bs).
        { intros A1 bs H B1 B2. eapply bytes_at_transport; [| exact MU3| cbn; lia]. eapply bytes_at_transport; [| exact MU2| cbn; lia].
          eapply bytes_at_transport; [exact H| exact MU1| cbn; lia]. }
        split; [apply (TB _ _ PAYB); [lia| rewrite to_bytes_length; unfold zlength in *; lia]|].
        split; [apply (TB _ _ CFGB); [lia| rewrite to_bytes_length, CLEN; unfold zlength in *; lia]|].
        cbn [ac_buf ac_cfg ac_pay ac_sp ac_lo ac_ab ac_lb blk_addr blk_size fst snd]. split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|].
        split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ ERR); cbn; lia)); cbn; lia)); cbn; lia|].
        split; [exact UP3|].
        split. { unfold prelro_cells0, harness_cells, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR a Ha).
                 transitivity (m2 (wz a)); [apply MU3| transitivity (m1 (wz a)); [apply MU2| apply MU1]]; unfold wz; rewrite unsigned_lit by lia; cbn; lia. }
        split; [exact MI3|]. split; [eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]|].
        eapply rauxv_ok_frame; [| exact MU3| exact WM3| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; lia| constructor]]].
        eapply rauxv_ok_frame; [| exact MU2| exact WM2| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor]]]].
        eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn; lia| constructor]]. }
    split.
    { (* spriv *)
      split; [| split; [| split; [| split; [| split]]]].
      - exists scr. apply (T3f _ _ ltac:(apply (T2f _ _ SC); cbn; lia)). cbn. lia.
      - unfold PCONSTS. cbn [ps_af ps_rep]. split; [exact BD3| exact PR3].
      - exists hn. exact HN3.
      - exists line. apply (T3f _ _ ltac:(apply (T2f _ _ LN); cbn; lia)). cbn. lia.
      - exists loc. apply (T3f _ _ ltac:(apply (T2f _ _ LOC); cbn; lia)). cbn. lia.
      - unfold sv_cells. cbn [sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1].
        apply (T3f _ _ ltac:(apply (T2f _ _ SV); cbn; lia)). cbn. lia. }
    split.
    { (* slots_inv *)
      unfold slots_inv, t_pconst. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed ac_k ac_cfg ac_pay k_prog k_cfg k_repeats k_terse k_step_max]. fold c0.
      split; [exact C0R|]. split; [reflexivity|]. split; [reflexivity|]. split; [symmetry; exact PLEN|]. split; [unfold zlength; rewrite CLEN; lia|].
      split. { unfold cfg_repeats. rewrite land3_mod4 by exact C0R. lia. }
      split; [apply cfg_terse_testbit; exact C0R|]. split; [apply cfg_step_max_shiftl; exact C0R| reflexivity]. }
    split; [reflexivity|].
    split.
    { (* spctx_ok *)
      unfold spctx_ok, pactx_ok. cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_cfg ac_pay blk_addr blk_size fst snd k_prog k_cfg k_repeats k_terse k_step_max]. unfold P_TR_FRAME, ARM_STACK_P.
      split. { split; [clear - SP16; Z.div_mod_to_equations; lia|]. split; [exact CE|]. split; [lia|]. split; [lia|]. split; [exact AB47| split; [exact INB| reflexivity]]. }
      split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|]. split; [exact CAP|].
      split; [exact FBP|]. split; [exact FBCF|]. split; [pose proof (Z.mod_pos_bound c0 4 ltac:(lia)); lia|].
      rewrite <- cfg_step_max_shiftl by exact C0R. pose proof (cfg_scale2_cases c0 C0R) as CC. unfold cfg_step_max.
      destruct CC as [E|[E|[E|E]]]; rewrite E; [left| right; left| right; right; left| right; right; right]; reflexivity. }
    (* presP *)
    eapply presP_trans; [| eapply presP_trans].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP| exact CE| lia| exact MU1| exact WM1|].
      constructor; [left; cbn; lia| constructor].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP1| exact CE| lia| exact MU2| exact WM2|].
      unfold PLIB_W_LO, PLIB_W_HI. constructor; [left; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia| constructor].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP2| exact CE| lia| exact MU3| exact WM3|].
      unfold PLIB_W_LO, PLIB_W_HI. constructor; [left; cbn; lia|]. constructor; [right; cbn; lia| constructor].
  Qed.

  Lemma frag_T_proof : frag_T_stmtP zstepD zkill_def zkill_inf zser_def zser_inf.
  Proof.
    unfold frag_T_stmtP. intros until bitmap.
    intros HP INB BA FBC LC CAP L0 L6 EBM AEF0 DSLC AUX SAB AB47 ST CE LO ERR UP UR MEMI FRM SO TP SP16 A0 A1 A2 A3. cbv zeta. unfold P_TR_FRAME.
    assert (HPE : PAEF_EXT = AddrP.d_allocinj_ext) by reflexivity. assert (HPB : PAEF_BLOCK = AddrP.d_allocinj_armed) by reflexivity.   (*            Orig r3: lia sees the values *)
    (* context facts *)
    pose proof ATOP_lo as AL. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
    unfold PTARGET_RUN_STACK in LO.
    set (usp := bv_unsigned sp) in *.
    set (config := hdr_config L content). set (payload := hdr_payload L content). set (c0 := nth 0 config 0).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR. fold usp in SPR.
    assert (LEN : length (zbytes content) = length content) by (unfold zbytes; apply length_map).
    assert (CLEN : length config = Z.to_nat L) by (unfold config, hdr_config; rewrite length_firstn, length_skipn; unfold zlength in *; lia).
    assert (PLEN : zlength payload = zlength content - 6 - L) by (unfold payload, hdr_payload, zlength; rewrite length_skipn; unfold zlength in *; lia).
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) config) by (unfold config, hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) payload) by (unfold payload, hdr_payload; apply Forall_skipn'; exact FBC).
    assert (C0R : 0 <= c0 < 256).
    { unfold c0. destruct (le_lt_dec (length config) 0) as [LE|LT]; [rewrite nth_overflow by lia; lia| exact (proj1 (Forall_forall _ _) FBCF _ (nth_In _ _ LT))]. }
    (* the config bytes at A + 2, the payload bytes at A + 6 + L *)
    assert (CFGB : bytes_at psegs m (A + 2) (to_bytes config)).
    { unfold config, hdr_config. rewrite to_bytes_firstn, to_bytes_skipn, <- zbytes_to_bytes. apply bytes_at_firstn.
      replace (A + 2) with (A + Z.of_nat 2) by lia. apply bytes_at_skipn; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    assert (PAYB : bytes_at psegs m (A + 6 + L) (to_bytes payload)).
    { unfold payload, hdr_payload. rewrite to_bytes_skipn, <- zbytes_to_bytes.
      replace (A + 6 + L) with (A + Z.of_nat (Z.to_nat (6 + L))) by lia. apply bytes_at_skipn; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)). destruct DSLC as (p1 & p2 & LP1 & LP2 & STC).
    subst a0 a1 a2 a3 tp. rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold usp.
    unfold wz, ptarget_run_entry. change (addr! (AddrP.f_target_alloc_init + 0x18)) with P_TARGET_RUN.
    (* T0: prologue to                 's entry *)
    eapply (tr_T0 _ usp lo (A + 2) L (A + 6 + L) (zlength content - 6 - L) (to_bytes config) m FR fc);
      [lia| lia| exact SP16| exact ST| lia| lia| unfold zlength in *; lia| lia| unfold zlength in *; lia| unfold zlength in *; lia
      | unfold u8ro; exact CFGB| rewrite to_bytes_length, CLEN; lia| left; unfold zlength in *; lia| exact MEMI|].
    intros m1 scr zs hn pr line vjunk loc y12 ZL SC BD HN LN VJ LOC SV ST1 PB1 MU1 WM1 MI1.
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RATP, P_ALLOCINJ_EXTEND, P_T1_ENTRY in *.
    assert (HPS' : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HPE' : PAEF_EXT = AddrP.d_allocinj_ext) by reflexivity.
    assert (HPB' : PAEF_BLOCK = AddrP.d_allocinj_armed) by reflexivity.   (*            Orig r7: after the blanket unfold, for the terms written later *)
    (* what survives the prologue's frame writes *)
    assert (T1f : forall A1 cs, rw_cells psegs m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1328 \/ usp <= A1 -> rw_cells psegs m1 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]. }
    assert (AEFc1 : rw_cells psegs m1 (PAEF_BLOCK + 16) [C8 el]) by (apply (T1f _ _ AEFc); cbn; lia).
    (*               (P_S01_T split): the cell size computed once (lazy), not by cbn over unary 4096 (2.3 s) *)
    assert (AEFd1 : rw_cells psegs m1 PAEF_EXT [CB 4096 ext])
      by (apply (T1f _ _ AEFd);
          lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
            let s := eval lazy in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with s end;
          lia).
    (*                   two cases *)
    assert (EXT : evt psegs (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
        ms2 = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RMallocRep.RATP) t0' t1' t2'
                       (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (Z.shiftr (t0_c0 L (to_bytes config)) 2)) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3' t4' t5' t6')
                 FR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) fc None m2 (seg_rom psegs)
        /\ munch [(usp - 1328 - ALLOCINJ_EXTEND_DEPTH, usp - 1328); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 /\ wmono psegs m1 m2 /\ mem_inv psegs m2
        /\ stk psegs m2 lo (usp - 1328)
        /\ rw_cells psegs m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
        /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegs m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
      (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2
               (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (Z.shiftr (t0_c0 L (to_bytes config)) 2))
               (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7
               s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None m1 (seg_rom psegs))).
    { exact (frag_T_ext sp gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s11 t3 t4 t5 t6 FR fc A cap L content AB lo FBC LC CAP L0 L6 el ext LEXT usp eq_refl SAB AB47 CE LO SP16 HPE HPB AL R1 R2 R3 R4 R5 config eq_refl SPR LEN CLEN FBCF m1 y12 ST1 PB1 MI1 HPS' HPE' HPB' AEFc1 AEFd1). }
    exact (frag_T_tail ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB p A cap L content AB lo errv bitmap HP INB FBC LC CAP L0 L6 EBM AEFa AEFb p1 p2 LP1 LP2 STC AUX usp eq_refl SAB AB47 CE LO ERR UP UR FRM SO SP16 HPE HPB AL R1 R2 R3 R4 R5 config eq_refl payload eq_refl c0 eq_refl SPR LEN CLEN PLEN FBCF FBP C0R CFGB PAYB m1 scr zs hn pr line vjunk loc y12 ZL SC BD HN LN VJ LOC SV MU1 WM1 HPS' HPE' HPB' T1f EXT).
  Qed.
End FrT.
