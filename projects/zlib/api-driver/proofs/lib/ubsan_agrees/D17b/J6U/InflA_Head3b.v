(*        (E12 follow-up,           ): InflA_Head3's second part (Module InflA_Head2: head_ok and its helpers), split
   off for the         cold bound; InflA_Head3 aliases the module under its old path. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflA_Head3a.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*      step 3,      text-local (         ,               ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_Head3b () := KReplay.lz_vm "#$-JC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!u5D!vJ>1Z!vC/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!tp@1C56Stdlib6ZArith6BinInt1Z3subC:!tNU4D17b3J6U8InflCtx65cv_sp!wn83and00!tR<2le!sB>t!u2=pow!sC<6modulo!vzZ6MemRel6mapped!v?i9INF_FRAME!svi;INF_SCRATCH!vB=ad!u5j5ic_sp!sri8IMG6_TOP!zt,5Lists7ListDef6Forall02I!x-Z!|&%8sideco!z<$!sobc_denot!uv]D6U6Segs6u8s6u_segs!tbZ9!tb%Tac3mkEC!#6X:3appK!sC;4list!#4h3!sF31!tpd6NoVal!u`e2F0!vLeF0'K!yfj1!vX=bool01K!#=c?5Instr;branch_!sx$2K!#8Uc4expr!tIV1!v4k6!u:k!zW=3nat!sEC1I!#=#<0I4!#6%%9micromega:ZM!s1';!#6>$!u1$!#@D=!|,%0K!sr56VarMap1!tT$!sD>!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!{U%!t|D4K!t|L!su77EnvRing5PE!{+&!stB3Op2!}>?!uO$1!v6<8B!t\&C!y#@CZ!sT$Checker_soundK!#Ec:1I!~tA0!t:A=!t:0C!yU<4f!x@5!tS%5False00C!#Be7not!#EBeed!t+88eq_ind_r!#?r;4la!vZ/!#E~53!#ICV5Hoare<land_m2_even!#?=B1!#>L`9scs!#>M%!#:2b=!t`%_of_rev!yo83and!#<xe7pins_ok!za=prod00I!#7ii0K!t7A1!#6;?2!#3wE8!sJF5!#3MH3!#4?D!t`G3!uj<!#RE&2!t^I5!t^E7!sIE!uLF4!~ofvv!z[d8vb_goalsI!#=o?!#D2d8f!t7&!|^erg!sp$!#Kh`6region00K!smh!#EmB2!#7C;7add_0_r!#5p`7flat_ok!#K[<snd!t1a6sok!t0@fst!#_0:?!s<2>Riscv!sE+8store_ok!#VT<to_na!#8Ed>symex_!t>+!}^5;ZifyClasses;rew_iff_rev!#>52Peano2le!#?B7!sk/5mkrel!uP=of!uP$!sF24Znat5Nat2Z6inj_le!#]g@;bv_unsigned!t_B7!uL&!sMB9and_morph!#?]8!v6%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!w2Eapp!sK69SatDivModCZ_mod_nonneg!s,&!wc<>pow_pos!sNC:pow!sJ&!#<L?3!#6Fd!#5T%!#6Fd;!{q&oundC=!ssU!#\L'<InflA_Head3b;!s3,23FXG8HeadBody4ilAd!{&A7Z_to_bv!#[2f7s6u_rom!#8,`9sym_state!#TZ[!#B~3:!sok;!#;Hasentry!#;Hc!sm&1I!w0k!#aia3run!|'e!uK$!t_%!#;8;6length!#p19x!u?c7regs_ok!#=Mb_r!#cyf6reg_i!vxe7changed!soesr_pins!v=a5sr_i!#APbinv_okI!#SJU6CatSim6msteps!#vSbmkst!uAa4s_pc!sia9mem!#TS_!w`+_log!sj[!#sN$9!s7$_out!#pN_!#:s$rmLib63SCR!wlW7CatExec6wbytes!#GPJ6BvBase=Z_to_le_!sc$!#^F9x!#^F-!$$,50!#<m@5bv_eq!#Cs76!#\R$!#\n;tra!}?c6sr_ge!#IXd:!#4V$_!#|Nb!xb/C!y]%scratch!#J\$!zWa>!zW+!#Gj$!ygWStoreOk<!yg%_grows".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
(*      step 2 (         ,               ): hide the context disjunctions from a symbolic run's lia calls *)
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.

Module InflA_Head2.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvKit OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6b OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflNeed6 InflA_Head1.
Import ListNotations.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition INV31 : Z := 0xef7bdef7bdef7bdf.

Lemma mod31_magic : forall x, 0 <= x < 2 ^ 64 ->
  ((x * INV31) mod 2 ^ 64 <? MOD31_MAGIC) = (x mod 31 =? 0).
Proof using.
  intros x Hx.
  assert (HI : (31 * INV31) mod 2 ^ 64 = 1) by reflexivity.
  assert (HC : 31 * (MOD31_MAGIC - 1) = 2 ^ 64 - 16) by reflexivity.
  set (y := (x * INV31) mod 2 ^ 64).
  assert (Hy : 0 <= y < 2 ^ 64) by (subst y; apply Z.mod_pos_bound; lia).
  assert (E31 : (31 * y) mod 2 ^ 64 = x).
  { subst y. rewrite Z.mul_mod_idemp_r by lia. rewrite (Z.mul_comm x INV31), Z.mul_assoc.
    rewrite <- Z.mul_mod_idemp_l by lia. rewrite HI. rewrite Z.mul_1_l. apply Z.mod_small. exact Hx. }
  unfold MOD31_MAGIC in *.
  destruct (Z.ltb_spec y 595056260442243601) as [LT|GE]; destruct (Z.eqb_spec (x mod 31) 0) as [D|ND]; try reflexivity; exfalso.
  - apply ND. rewrite <- E31. rewrite (Z.mod_small (31 * y) (2 ^ 64)) by lia. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  - pose proof (Z.div_mod x 31 ltac:(lia)) as E. rewrite D, Z.add_0_r in E.
    assert (Hq : 0 <= x / 31 <= 595056260442243601 - 1) by (split; [apply Z.div_pos; lia | ]; apply Z.div_le_upper_bound; lia).
    assert (Ey : y = x / 31).
    { subst y. rewrite E at 1. rewrite <- Z.mul_assoc, (Z.mul_comm 31), <- Z.mul_assoc. rewrite <- Z.mul_mod_idemp_r by lia.
      rewrite (Z.mul_comm INV31 31), HI, Z.mul_1_r. apply Z.mod_small. lia. }
    lia.
Qed.

(* [comment removed for export] *)
Definition INV31X : Z := -38083600668303590433.
Lemma hx_exec : forall h, 0 <= h < 2 ^ 64 -> (h * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + h / 2 ^ 8 = hx h.
Proof using.
  intros h Hh. unfold hx. f_equal.
  rewrite <- (Z.mod_small (h mod 2 ^ 8 * 2 ^ 8) (2 ^ 16)) by (pose proof (Z.mod_pos_bound h (2 ^ 8) ltac:(lia)); lia).
  rewrite <- !Z.shiftl_mul_pow2 by lia. rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.shiftr_spec, !Z.land_spec by lia.
  destruct (Z_lt_le_dec n 16).
  - rewrite (Z.ones_spec_low 16 n) by lia. rewrite (Z.ones_spec_low 64 (n + 48)) by lia. rewrite !andb_true_r.
    rewrite Z.shiftl_spec by lia. destruct (Z_lt_le_dec n 8).
    + rewrite (Z.shiftl_spec_low _ 8 n) by lia. rewrite Z.testbit_neg_r by lia. reflexivity.
    + rewrite Z.shiftl_spec_high by lia. rewrite Z.land_spec, Z.ones_spec_low by lia. rewrite andb_true_r. f_equal. lia.
  - rewrite (Z.ones_spec_high 16 n) by lia. rewrite (Z.ones_spec_high 64 (n + 48)) by lia. rewrite !andb_false_r. reflexivity.
Qed.
Lemma inv31_exec : forall x, (x * INV31X) mod 2 ^ 64 = (x * INV31) mod 2 ^ 64.
Proof using. intros x. rewrite <- Z.mul_mod_idemp_r by lia. change (INV31X mod 2 ^ 64) with INV31. reflexivity. Qed.

(* [comment removed for export] *)
Lemma land_pow2_0 : forall x n, 0 <= n -> (Z.land x (2 ^ n) = 0 <-> Z.testbit x n = false).
Proof using.
  intros x n Hn. split.
  - intros H. apply (f_equal (fun z => Z.testbit z n)) in H. rewrite Z.land_spec, Z.pow2_bits_true, andb_true_r, Z.bits_0 in H by lia. exact H.
  - intros H. apply Z.bits_inj'. intros m Hm. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec n m) as [<-|NE]; [rewrite H; reflexivity | apply andb_false_r].
Qed.
Lemma szwrap64_nonneg : forall y, 0 <= y < 2 ^ 64 -> (0 <= szwrap 64 y <-> y < 2 ^ 63).
Proof using.
  intros y Hy. unfold szwrap. change (2 ^ (64 - 1)) with (2 ^ 63).
  destruct (Z_lt_le_dec y (2 ^ 63)) as [L|G].
  - rewrite Z.mod_small by lia. lia.
  - rewrite <- (Z.mod_unique_pos (y + 2 ^ 63) (2 ^ 64) 1 (y + 2 ^ 63 - 2 ^ 64)) by lia. lia.
Qed.
Lemma lt63_testbit : forall y, 0 <= y < 2 ^ 64 -> (y < 2 ^ 63 <-> Z.testbit y 63 = false).
Proof using.
  intros y Hy. rewrite Z.testbit_false by lia. split.
  - intros L. rewrite Z.div_small by lia. reflexivity.
  - intros H. destruct (Z_lt_le_dec y (2 ^ 63)) as [L|G]; [exact L|]. exfalso.
    assert (E : y / 2 ^ 63 = 1).
    { symmetry. apply Z.div_unique_pos with (r := y - 2 ^ 63); lia. }
    rewrite E in H. cbv in H. discriminate.
Qed.
Lemma bit13_exec : forall h, 0 <= h < 2 ^ 64 ->
  (Z.land (h / 2 ^ 4) 512 =? 0) = (0 <=? szwrap 64 (h * 2 ^ 50)).
Proof using.
  intros h Hh. rewrite <- (szwrap_mod 64 (h * 2 ^ 50)) by lia.
  assert (Hy : 0 <= (h * 2 ^ 50) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  assert (T1 : Z.testbit (h / 2 ^ 4) 9 = Z.testbit h 13) by (rewrite Z.div_pow2_bits by lia; reflexivity).
  assert (T2 : Z.testbit ((h * 2 ^ 50) mod 2 ^ 64) 63 = Z.testbit h 13).
  { rewrite Z.mod_pow2_bits_low by lia. rewrite Z.mul_pow2_bits by lia. reflexivity. }
  replace 512 with (2 ^ 9) by reflexivity.
  destruct (Z.eqb_spec (Z.land (h / 2 ^ 4) (2 ^ 9)) 0) as [E|NE]; destruct (Z.leb_spec 0 (szwrap 64 ((h * 2 ^ 50) mod 2 ^ 64))) as [G|L]; try reflexivity; exfalso.
  - apply (proj1 (land_pow2_0 (h / 2 ^ 4) 9 ltac:(lia))) in E. rewrite T1, <- T2 in E.
    apply (proj2 (lt63_testbit _ Hy)) in E. apply (proj2 (szwrap64_nonneg _ Hy)) in E. lia.
  - apply NE. apply (proj2 (land_pow2_0 (h / 2 ^ 4) 9 ltac:(lia))). rewrite T1, <- T2.
    apply (proj1 (lt63_testbit _ Hy)). apply (proj1 (szwrap64_nonneg _ Hy)). exact G.
Qed.

(* [comment removed for export] *)
End FXG.
Ltac wrap_brc Hw :=
  lazymatch goal with
  | |- _ mod _ <> _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; cbv; discriminate
  | |- _ <> _ mod _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; cbv; discriminate
  | |- _ mod _ = _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity
  | |- _ / _ = _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section HeadBody.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE in X;
    destruct X as (HF & G9 & G22 & G14 & G19 & G26 & G12); open_fixa HF.
  (* [comment removed for export] *)
  Definition hje_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (20, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 36%nat); (12, EVar 41%nat)].

  (* [comment removed for export] *)
  Definition ilAd : cfg := CFG [] [] [EVar 32%nat] [] [].

  Lemma MFRAME_of_scratch : forall p M M',
    agree_out (SCR v) M M' -> (forall x : word, M x <> None -> M' x <> None) -> MFRAME v p p M M'.
  Proof using.
    intros p M M' Hag Hg. split; [lia|]. split; [exact Hg|].
    intros x N1 N2 N3 N4. apply Hag. unfold SCR, INF_FRAME, INF_SCRATCH in *. clear - N1. intros [Hin | Hin]; [| exact Hin]. lia.
  Qed.

  Lemma adler_null6 : forall R M (ra : Z),
    getr R 11 = zw 0 -> getr R 12 = zw 0 -> getr R 1 = zw ra -> getr R 2 = zw (cv_sp v - 256) -> 0 <= ra < 2 ^ 64 -> ra mod 2 = 0 ->
    mapped M (cv_sp v - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) ->
    exists R' M', msteps s6u_segs (mkst R (Z_to_bv 64 AddrU.f_adler32) M s6u_rom) (mkst R' (Z_to_bv 64 ra) M' s6u_rom)
      /\ getr R' 10 = zw 1 /\ (forall rg, reg_in rg [12; 10; 13; 14]%bv = false -> getr R' rg = getr R rg)
      /\ agree_out (SCR v) M M' /\ (forall x : word, M x <> None -> M' x <> None).
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflA_Head3b ()) [] "#,=Np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1Bg003nS1Cg004LS1D!s_%4fS1Ef2g005hS1FQ!ti$6KS1GQ11Q!t|%HO1S1Ig006iS1Jg007ES1KQ15Q1IO2dO3O2g007hS1Lg008mS1MO1O3Q!t2$Q1Ef3Q!t$$Q1G!uW'1!uZ+NO1S1OO1S1PQ1JQ!s~&P!s~&Q1LQ!st34!st-3O1!s\-!s7%!sa,f2!s`15!tV1!tP&Q!sh-Q!sc,g009KS1Rg009hS1Sp,1vO1!u:-;!se%TO1S1UO2S1VO1S1WO3g00;4S1Xg00;OS1YQ1Mf4!vB$;kS1Zf4g00<GS1[Q1Q!sv$!xB$\O2S1]O2O2!u#$Cg00<dS1^f!te%Q1M!t$$=Df7Q1R!s%$!tb&g00>IS1_O2S1`g00?YS1aO2S1bg00@kS1cQ1_Q1aO2!sh$AHp,1vp,1CO2Q1XQ1YQ1cQ1cg00BTQ1_O2!sR$!t,+!sL&Z!s7+Q!u0,1!s%1!vp&dO1!s/%eO1S1fO2S1g!uM'Q1^Q!vk0!{A$hO2S1i!uZ$S1jO2S1k!vO$CcS1lg00DDS1mg00EMS1ng00FTS1of9g00GaS1pf:g00HfS1q!vW%ICS1rQ1Cf8Q!s-$Q1Vg00IcS1sQ1CO1O3S1t!v'$JCS1u!s0$KKS1vg00LOS1wO4S1xO3S1yg00MTS1zg00N]S1{g00O=g00OoS1|!zZ$Q1|!z9+1S1}O4S1~!tF$mQ1zQ!sY$Q8Q!sT/MO1O4S20!sL%g00Qjg00S3S21g00T<S22Q!s%~2g00T[S2!u$%24O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO1S2MO1S2NO1S2OO1S2PO1S2QO1S2RO1S2SO1S2TQ1sQ1m!w}$2UO3S2VQ1Jg00U:S2WQ1sg00UVS2X!{q$VBS2YQ!s3'bS2Z!xa$g00W@S2[!s3+^g00XBS2\!s8'XmS2]g00YLS2^Q2^g00YlS2_g00ZLS2`Q!sQ&Q2]Q!sG$Q!sB$[0S2a!z5%[[S2b!z,$MO2S2cg00\>Q!s9&!#4K&S2dO4g00\eS2eO7O6g00]E!t',_O2S2fg00]gf0f2g00^YS2gg00_3S2hQ1{O2S2iQ1DQ2hg00_Sf0f2O2Q1{O3dg00`?!tQ%f1O3O4S2ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$!}^+M!u&+3g00`^!#9@$f0i237__arith!sW$3i247liafas!sh%4g00a;S2k!#4w'aTS2lQ1x!{c+2S2mQ!s9&}O2O3O1eQ1nQ1of9!s;$~O4eQ1l!|R$yQ20Q2UQ2g!vz'!tq&2mQ2mO3!s`020!s`1!yS+g00bYS2n!~u&C!#8e&Lf0O1Q1Lf9O1O3i251zpB0125!t>$!sG$8O1O2g00c7S2of8g00cUS2p!#9;,2q!sG$d3f8f2O2O6!t++Q2o!u_&2SO2S2rQ2qO2!t@$Q2rO1!u53TO4eg00e:!u7%O2O6O6!y;$e[S2s!v@,!#3f$~Q2V!xU%teQ2tg00fc!s?$!sy$:Q1pf;Q1q!uf$rQ1Cf9Q1tO3Q1uO3Q1vQ1wO4S2!s3$!sw$2T!s/'0!t1,!}5+O3O3S2vf0O4Q!tZ%:Q2uQ2vO4S2weQ2wg00h2S2x!#<c+<!#<c&IQ1JO3O2S2y!#=m-X!sQ6P!sQ$S2zO2S2{!sT,S2|!sW9!#>I'!t/%}Q1Lf:!sX%~!sX9Q!sS'30Q1WO3S31Q2WO2S32O2S33O2f9Q2xQ2|Q33f8!s1$~Q32f7Q2xQ!sS$f6Q1JO4!s$%!t4,!uU%2lQ1pf<!wB0:!wB634!{{,O1S35!v2/2{Q!s72}!t&&34!yf$!va130!sD-1Q22Q2RO1S36O1S37!sT&2WO2!s$%S38eQ38eg00hMQ34f<Q1rg00iVS39!}o%j6S3:O2S3;g00k?S3<Q1CQ3:!x<$!#:g&Q1rQ3;Q!sB,P!sB>!wp&2S!sB6QQ37O4Q1sQ3;!z,'O3S3=O3S3>eQ3>Q2x!#@A&Mf;O2S3?Q1Zf;Q1]O2S3@!#@:%!sH&Q1VO2S3AQ1ZQ1VQ1gO2S3BO2S3C!u}$!x8$?Q3@Q1JQ2Wp-0!wr$sQ2XO1Q!#9<+k_S3DQ1Cf1O2S3EQ!#9<+l=S3F!#8g9laS3G!sB7Q!#9B8Q2aQ1CQ2cg00mES3Hg00mlS3I!tc$!zi$JO4Q2eO7S3Kg00nOS3L!sp7f3O6S3MO7g00o3S3NQ2^O1Q3KO8Q2fQ2j!#8X$!#8L$!#8C$i264__x1pB0126i274__p!s4%7!v6'!w>'0O2f1O2!s4&1O2!#8h$pB1126!s+$7f0Q1Zf=!w]$f=f8O3!#8y&8;!#8y%_de!#9v$8!wD?Q!w5,Q!w09Q!w':3M!w-A3Jg00oUS3Og010<S3P!wD$!#=C$QO2S3QQ1<O3S3R!w<+SO7Q!vl+S!vl=!vd%!v\2f1Q1Zf0Q!#I[&Zf1!s2$!v\9!vz$=!v\1!vM%O4!zv$CQ2W!s/$AQ3B!vay!v^?g010_S3T!vi$T!vY-G!#R/6!s%AdO1S3UO1O1S3V!#JZ$!s$9S3!}l$!t7%UO2S3XO3!tG:1Q1NO1S3YO1S3Z!sd%[!s,%\O2S3]O3Q3HQ!|b-^Q3MO7S3_!xR+!}_BQ3Hg011BS3`!yh%Q3XO3S3a!sy&!y7R!#NH'Q3W!uU$Q!tx%bf0O2S3c!#4,$d!#52&Rf1!u{&e!y[;k!#N%'f5!y[1!yG+!},v!#5LV3JQ3OQ!}:%3QQ10Q1eO1O3S3f!wf+gQ!#5E94O6O7O7S3h!x$I3a!t;$f!wmPi294__p!s:%9!vX-!~7$X!~:&gO2S3if!#<N%jQ1ZQ3e!s=$!wh5!s+$9f0Q1jQ1YQ3b!#Sy,S3!x&04!~_2!#?^$!#;2-g011eS3lQ1pf=!#?\/;!#?\6mQ2RO2S3nO2!tr$n!#4E'!#<,,3lQ3mQ36O2S3o!sO&o!uC$O2!#?-%S3peQ3peg012jQ3mQ1rQ39g0144S3qQ1CO2S3rQ3<Q!s4$Q2RQ1]!#>9%!s=-36Q1g!#>9%rO1S3s!#>8$tO2S3ueQ3u!zo%eQ2Weg014SQ1pf>!u^0<!u^5Q3sO2S3veQ3vQ2xg015]S3wQ1of>Q1pf?!sg0=!vG7xQ3<g016fS3yQ2hg017mS3zQ37Q2pQ3[O1S3{!#W_$3|g0194S3}O4S3~O4S40Q1XQ!t?'!sr$Q!sm$Q!sh+18O1S41!sh%42Q1{O4S43O4S44!scE9O1S45Q41O3S46!sc&7O4S48!scE2Q1OO1S4!sk$:Q45O3S4;!sk&<O4S4=!skE:O1S4>Q4:O3S4?!sc&@O4S4A!tPH!s%%4O1S4BO1S4CO1S4DO1S4EQ4>O3S4F!s{&GO4S4H!s{G!uH%IO1S4JQ4EO3S4K!sk&LO4S4M!skD3VO1S4NQ4JO3S4O!sc&PO4S4Q!tPE;O1S4RQ4NO3S4S!sc&TO4S4U!v2N1Q17O1S4!tY$W!#;G%4XQ4RO3S4Y!s}&ZO4S4[!v4HD!sh%\Q4XO3S4]!sh&^O4S4_!tgNHO1S4`!t_'aQ4\O3S4b!su&cO4S4d!t_HI!sh%eQ4aO3S4f!sh&gO4S4h!shA3{Q4eO3S4i!s[&jO4S4k!#O%$4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2Q2n!~o$V!#=%,MQ1cQ1VQ3{O2S4xO2S4yQ1Y!#CQ%S4zO2!#V0&xQ!sA$!sf$!sB${!#Bxb!#?sN!#Bg%3a!#AI%!u#%|O3S4}!#<4&4~!#?|O!#?U+cQ3e!sx%50O2S51!#?YC7O3S52!#:X-S53!#?_e!#=|MHQ!#I4+54!upJ!#=w13!#=4$e!x@%55!#=_@!#=N-7O4S56!#=Q2!yb$1MO2S57g019TQ1VO1S58O6!z002l!{^$7O2S59!w@&:O2S5;!#DW%59!#^K%!tf$<O2eg01:5S5=!s_$|O2eQ2hp-0g01;;S5>!|P'~O3g01;XS5?!|n'g01<]S5@!sI-S5AO4Q!ss%5AO2n010!s#$20101eQ40e!{W$4Q4w!|E4!|H141O2S5BO2S5CQ4z!#n6'!#;>$2S5D!#cU&1=:S5EQ1of?Q1LQ5BO1S5Fg01>:S5GQ1RQ1M!su$O1S5HO4Q1{O3O2!}8/1XQ5CQ4{!t4%!t%'Q!s|%>Q5FQ2:!s_&S5IO2!#Q5y^!s@<gQ3MO7O7S5J!#P\+!#V$W!~R6!w1%KO3S5L!{`+MQ54!#KUT3c!s+$if1O2O2S5N!xE03e!t:&OO2S5PQ55!#KL:j!~q2Q!{x/Q2xQ5DQ5I!wM%!wG4!#l,%!wL+!v0@5KQ3HQ2c!uo&!ue;Q5Df0!tS-4g01>ZS5R!y8&BQ2:!#7^l5M!#6pR5P!vg5Q!#6H0!#6E~!#6E1!yv$5L!#Sm,8O1S5SO2S5TO3S5U!#6f/!#6c^1cQ5OQ5S!#5'%!#6h:Q!#6S0!v&%g01?jg01@US5VQ22Q23O1Q2:!#]?%!#bV%!u,%Wg01@oS5X!#KE%5Vg01ATS5YQ1Yg01B4!sg+!#c7'g!ut'3O1O2Q2:Q5S!s<&!s{%ZO<!z|a2dQ3HQ5T!z|DW!z|'!#O~%4S5[Q1=!}U&5Bg01BVS5\Q1<f0O2S5]!#N{$5]!w$$BQ5YQ2:O1S5^O2S5_O2O2f8f1g01C@S5`!so+Q!sj%!~E$aO2S5b!sm$aQ5_O2S5c!#6a%!s<'!t'&S!#h,%5dg01CgS5eQ5bQ5c!sO31Cf0i2:1x!x{$:Q5SO1S5fO2S5gO2g01DPS5hQ5bO1Q5X!wE$CQ1Z!s^$!sY&!s4$!wI$hQ1Zf1f0O2O1i2;1y!sH$;!sN%S5i!u+$a!ww'!uC$jQ5_Q5gg01DnS5k!t/'!s%/c!t;0!s19c!sS&!t%$g01E!|?$!s1$F7Q1c!td&4O2i2<1m!s]$<i2=1n!s1$=S5l!vU$B!tk'BO2Q5^Q5fg01F[!za&!u]&YQ5Y!tW:3q!sg'Yf0O1!#;Y%:!zh&5ZO<S5mOBO<O6f0O4Q!we$G@S5nf@!#cx$5o!#8,$f@!#f\&!s>&p!s4'^fB!s9$!}R-000S5qg01H1S5rQ1QQ1!x1$s!wc$!sh't!sh'f!zI%1M!#Xc0!sl$uQ5p!~$%HYS5v!sr%f1O3pB0000i2>2Ha!uL$>S5w!sS%!s~'!#YX0>S5xQ!t\&\O2S5yQ!tQ,\!tQ,]!tQ3z!s|&!tL&\!tL,!tF'{!tF1]!tF3|Q5n!$-`,hO2S5}!sT'!$/y,!s7%h!s1,i!tZ3~!xf'!#nO21I=Q1CQ!#nR$2O2f!#3o'O4S60!#fluQ5LQ3HQ!#nJ%!#{=%2S61!#4Z'!sc?61Q3OQ5U!#8p&7!#A,_!#eC%aQ3]O3S62Q3HQ!tWP!#:p$62!#Aq&X!sp$O3!tm+S63!#:dBi2?4__x!s4%?!wo'!#fA'Rf0!#er$64!#A\$65!#pA$Zf1Q1cQ65!#9'$66!#_['YQ1RQ3e!#fr$67!$'Y$Zf2!sU$7!s|$U!sC$!#6\%68!#;e3?f0!#7X%9O2!#BS069!#9$$i2@7__sat1!#<'$@i2A!s7&!#9B$Ai2B!s7&5!s7$Bi2C!s7&!#<d$Ci2D!s7&7!s7$Di2E!s7&8!s7$Ei2F3Hx!vU%FO2i2G2H!#84$G!#4C$O8O4O4Q57Q!#Le'!#E1,59!vS&:O2Q5<!#I?91LQ6:O1Q!#I}/eQ!#LB+Q42O4!#Lq%Q!#Ll'43O3!sK/!#Lb'43O3S6;!#Lb'6;!#Lb54!#Lb$8Q4v!#z&-!#LV&5O2S6!u#$YQ5B!#e&-YQ!#`6$2S6=!u?6<O1S6>!#K`,6?O!#K`b!#J}w!uX$@O3S6A!#J}&6B!#3BG!#DO'!#KOP!#K=5!tR$CO2S6D!w/$O!w/&!#G\6!#K336=Q6?!#K3f6@Q3HQ5K!#C5B6=!#K30Q!#K-&6<!#K-o6B!#K-R6D!#K-~!#K-W6AQ5TO3S6E!#Jsn6C!#JsT!#Gy-6<Q!#Gj06<Q5^O2S6F!#Gb&Q!#G]'6<!#E6$6G!#Fl%6FO2S6H!~g%!s<+!sl&!#GS&6IQ5eQ6GQ6H!sJ4fO2S6JO2Q5hQ6G!#G4?!#Fg'5jQ6FQ6JQ!#FW^5lQ6<!zf$g!wc$<!#Ep&Q!#Dx/6IQ5oQ5qQ5sQ5uQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q!#@\:Q!#@>x6A!#>US6E!#@-4!#>GD!#>?864!#4T%K!#>50K!#>5%LO2O2Q!#=Y6Q!#=@&!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!#I`%!#<I0!#<A5!t_$M!#:;$6:!#:;,!#:07MO1Q!#_X$41!sb$!$75$!#<V76!#<V67!#<V:7O3S6N!#<V+N!#<V58!#<V$=Q4u!#<V6:O2S6O!uA&<!#<V1:!ua&P!uL6OO1S6Q!#<V-R!#<V~!#<V\!uX$SO3S6!#Uf&S6U!{ZG!#<Vm!tR$VO2S6W!w/$C!#<VOPQ6R!#<VgS!~%$@!#<VCP!#<V:O!#<VpU!#<VSW!#<V~!#<VXT!#<V%X!#<VoV!#<VaO!#<V2O!#<V%Y!#<V5O!#<V%Z!#<V&YO2S6[!#5&%Z!#<2,O!#<V,\Q5eQ6ZQ6[!sJ4fO2S6]!#<V%Z!#<VLYQ6]!#<VcO!zf$!#<V$O!#<V9\!#<V~!#<VXT!#<VTX!#<Vp:O2S6^!#<V0^!#<V%_!#<V~!#<V:!t_$`!#:;%M!#<V-!#:06`!#<V+5!sb$!#<V=;!#<V6<!#<V:<O3S6a!#<V+a!#<V5=!#<V$AQ4t!#<V6>O2S6b!uA&O!#<V1>!ua&c!uL6bO1S6d!#<V-e!#<V~!#<V\!uX$fO3S6g!#<V'h!{ZG!#<Vm!tR$iO2S6j!w/$V!#<VOcQ6e!#<Vgf!~%$S!#<VCc!#<V:b!#<Vph!#<VSj!#<V~!#<VXg!#<V%k!#<Voi!#<Vab!#<V2b!#<V%l!#<V5b!#<V%m!#<V&lO2S6n!#5&%m!#<2,b!#<V,oQ5eQ6mQ6n!sJ4fO2S6p!#<V%m!#<VLlQ6p!#<Vcb!zf$!#<V$b!#<V9o!#<V~!#<VXg!#<VTk!#<Vp>O2S6q!#<V0q!#<V%r!#<V~!#<V:!t_$s!#:;%`!#<V-!#:06s!#<V+:!sb$!#<V=?!#<V6@!#<V:@O3S6t!#<V+t!#<V5A!#<V$HQ4s!#<V6EO2S6u!uA&b!#<V1E!ua&v!uL6uO1S6w!#<V-x!#<V~!#<V\!uX$yO3S6z!#<V'{!{ZG!#<Vm!tR$|O2S6}!w/$i!#<VOvQ6x!#<Vgy!~%$f!#<VCv!#<V:u!#<Vp{!#<VS}!#<V~!#<VXz!#<V%~!#<Vo|!#<Vau!#<V2u!#<V$70!#<V5u!#<V$71!#;t%70O2S7!~g&!s<+!sl&!#<V&73Q5eQ71Q72!sJ4fO2S74!#<V$71!#<VK70Q74!#<Vcu!zf$!#<V$u!#<V873!#<V~!#<VXz!#<VT~!#<VpEO2S7!#~m07!#~m%76!#<V~!#<V:!t_$7!#:;%s!#<V-!#:0577!#<V+>!sb$!#<V=F!#<V6G!#<V:GO3S78!#<V'78!#<V5H!#<V$MQ4r!#<V6JO2S79!uA&u!#<V1J!ua&:!uL69O1S7;!#<V,7<!#<V~!#<V\!uX$=O3S7>!#<V&7?!{ZG!#<Vm!tR$@O2S7A!w/$|!#<VN7:Q7<!#<Vf7=!~%$y!#<VB7:!#<V979!#<Vo7?!#<VR7A!#<V~!#<VW7>!#<V$7B!#<Vn7@!#<V`79!#<V179!#<V%C!#<V479!#<V%D!#<V&CO2S7E!#<V%D!#<2+79!#<V,FQ5eQ7DQ7E!sJ4fO2S7G!#<V%D!#<VLCQ7G!#<Vb79!zf$g!wc$9!#<V9F!#<V~!#<VW7>!#<VS7B!#<VpJO2S7H!#<V0H!#<V%I!#<V~!#<V:!t_$J!#:;$77!#:;,!#:07J!#<V+E!sb$!#<V=K!#<V6L!#<V:LO3S7K!#<V+K!#<V5M!#<V$QQ4q!#<V6NO2S7L!uA&9!#<V1N!ua&M!uL6LO1S7N!#<V-O!#<V~!#<V\!uX$PO3S7Q!#<V'R!{ZG!#<Vm!tR$!zn$T!w/$@!#<VOMQ7O!#<VgPQ3HQ7=!#<VCM!#<V:L!#<VpR!#<VST!#<V~!#<VXQ!#<V%!$^[o7S!#<VaL!#<V2L!#<V%V!#<V5L!#<V%W!#<V&VO2S7X!#5&%W!#<2,L!#<V,YQ5eQ7WQ7!sJ5fO2S7Z!#<V%W!#<VLVQ7Z!#<VcL!zf$!#<V$L!#<V9Y!#<V~!#<VXQ!#<VTU!#<VpNO2S7[!#<V0[!#<V%\!#<V~!#<V:!t_$]!#:;%J!#<V-!#:06]!#<V+J!sb$!#<V=O!#<V6P!#<V:PO3S7^!#<V+^!#<V5Q!#<V$UQ4p!#<V6RO2S7_!uA&L!#<V1R!ua&`!uL6_O1S7a!#<V-b!#<V~!#<V\!uX$cO3S7d!#<V'e!{ZG!#<Vm!tR$fO2S7g!w/$S!#<VO`Q7b!#<Vg!v>$7P!#<VC`!#<V:_!#<Vpe!#<VSg!#<V~!#<VXd!#<V%h!#<Vof!#<Va_!#<V2_!#<V%i!#<V5_!#<V%j!#<V&iO2S7k!#5&%j!#<2,_!#<V,lQ5eQ7jQ7k!sJ4!{Q$m!#<V%j!#<VLiQ7m!#<Vc_!zf$!#<V$_!#<V9l!#<V~!#<VXd!#<VTh!#<VpRO2S7n!#<V0n!#<V%o!#<V~!#<V:!t_$p!#:;%]!#<V-!#:06p!#<V+N!sb$!#<V=S!#<V6T!#<V:!~>$q!#<V+q!#<V5U!#<V$[Q4o!#<V6XO2S7r!uA&_!#<V1X!ua&s!uL6rO1S7t!#<V-u!#<V~!#<V\!uX$vO3S7w!#<V'x!{ZG!#<Vm!tR$yO2S7z!w/$f!#<VOsQ7u!#<VgvQ3HQ7!%1{C7s!#<V:r!#<Vpx!#<VSz!#<V~!#<VXw!#<V%{!#<Voy!#<Var!#<V2r!#<V%|!#<V5r!#<V%}!#<V&|O2S7~!#5&%}!#<2,r!#<V+80Q5eQ7}Q7~!sJ4fO2S81!#<V%}!#<VL|Q81!#<Vcr!zf$!#<V$r!#<V880!#<V~!#<VXw!#<VT{!#<VpXO2S82!#<V/82!#<V$83!#<V~!#<V:!t_$4!#:;%p!#<V-!#:0584!#<V+R!sb$!#<V=Y!#<V6Z!#<V:ZO3S85!#<V'85!#<V5[!#<V$_Q4n!#<V6\O2S86!uA&r!#<V1\!ua&7!uL66O1S88!#<V,89!#<V~!#<V\!uX$:O3S8;!#<V&8<!{ZG!#<Vm!tR$=O2S8>!w/$y!#<VN87Q89!#<Vf8:Q3HQ7v!#<VB87!#<V986!#<Vo8<!#<VR8>!#<V~!#<VW8;!#<V$8?!#<Vn8=!#<V`86!#<V186!#<V$8@!#<V486!#<V$8A!#;t%8@O2S8B!~g%!s<+!sl&!#<V'CQ5eQ8AQ8B!sJ4fO2S8D!#<V$8A!#<VK8@Q8D!#<Vb86!zf$g!wc$6!#<V9C!#<V~!#<VW8;!#<VS8?!#<Vp\O2S8E!#<V0E!#<V%F!#<V~!#<V:!t_$G!#:;$84!#:;,!#:07G!#<V+X!sb$!#<V=]!#<V6^!#<V:^O3S8H!#<V+H!#<V5_!#<V$dQ4m!#<V6!|n$I!uA&6!#<V1a!ua&J!uL6IO1S8K!#<V-L!#<V~!#<V\!uX$MO3S8N!#<V'O!{ZG!#<Vm!tR$PO2S8Q!w/$=!#<VOJQ8L!#<VgMQ3HQ8:!#<VCJ!#<V:I!#<VpO!#<VSQ!#<V~!#<VXN!#<V%R!#<VoP!#<VaI!#<V2I!#<V%S!#<V5I!#<V%T!#<V&SO2S8U!#5&%T!#<2,I!#<V,VQ5eQ8TQ8U!sJ4fO2S8W!#<V%T!#<VLSQ8W!#<VcI!zf$!#<V$I!#<V9V!#<V~!#<VXN!#<VTR!#<Vp!xr$X!#<V0X!#<V%Y!#<V~!#<V:!t_$Z!#:;%G!#<V-!#:06Z!#<V+\!sb$!#<V=b!#<V6c!#<V:cO3S8[!#<V+[!#<V5d!#<V$hQ4l!#<V6eO2S8\!uA&I!#<V1!#8p&]!uL6\O1S8^!#<V-_!#<V~!#<V\!uX$`O3S8!&>t&S8b!{ZG!#<Vm!tR$cO2S8d!w/$P!#<VO]Q8_!#<Vg`Q3HQ8M!#<VC]!#<V:\!#<Vpb!#<VSd!#<V~!#<VXa!#<V%e!#<Voc!#<Va\!#<V2\!#<V%f!#<V5\!#<V%g!#<V&fO2S8h!#5&%g!#<2,\!#<V,iQ5eQ8gQ8h!sJ4!sf$j!#<V%g!#<VLfQ8j!#<Vc\!zf$!#<V$\!#<V9i!#<V~!#<VXa!#<VTe!#<VpeO2S8k!#<V0k!#<V%l!#<V~!#<V:!t_$m!#:;%Z!#<V-!#:06m!#<V+a!sb$!#<V=f!#<V6g!#<V:gO3S8n!#<V+n!#<V5h!#<V$k!&V3%1X!&:G%8\!#<C0!&<F$2S8o!u954xO1S8p!#<C-q!#<C~!#<C%4~!zYG!#;U`51!v'$c!#;?OoQ8q!#;?f4|Q3HQ8`!#;?Co!#;?94xQ2:Q!&<J~!&<J3T!u/$}!#9S%r!#9Sn50!#9S`4x!#9S14x!#9S%s!#9S44x!#9S%t!#9S&sO2S8u!~#&t!#9/+4x!#9S,vQ5eQ8tQ8u!sJ4fO2S8w!#9S%t!#9SLsQ8w!#9Sb4x!xz$g!wc$x!#9S9v!#9S~!#9SW4}!#9STr!#9So3{O2S8x!#9S0!x_%S8y!#9S~!#9S,!&C_$8m!#9@-!#7,55:!#9@+!&H`$!#9@=i!#9@6j!#9@:jO3S8z!#9@+z!#9@5ke!&uL,!s$7g01I[!t'+1rQ39!t-%O2S8{Q3~Q1rQ8{Q43!s/'7!s/'<!s/'@!s/'G!s/'L!s/'P!s/'T!s/'Z!s/'^!s/'c!s/'g!s/'jQ1sQ8{!&s\+!s$7S8|O4S8}eQ8}g01Jep,2fxQ1og01L2S8~!'/v836O1S90!&hw/91Q1rQ2hQ1{!s/-sQ2h!tQ%S92Q1sQ1?Q3:!sW%3Q3=Q3tQ8|f!ut$1Cf>Q1tO3S94Q1u!&]$$!&i\62!'6B0!s5'3YO1S95O!&ji9O1S96g01MZS97Q1<Q96O2S98f?g01N@S99g01OLQ2SQ1rQ3:Q21!&;W%!s4%!s='37!sF-5!sF,1Q26!s407!s408!s409!s40:O1S9:!s7-;O1S9;!s7&1}!s/'!'5g&!s45g01PVg01Q_S9<!vR$:O1!sq$<O1S9=O2!&10%!sa$9<Q1hQ!s<%!tB+A!ta0B!s40C!s40DO1S9>!s7-EO1S9?!s7-FO1S9@!s7-GO1S9A!s7-HO1S9B!s7-IO1S9C!s7-JO1S9D!s7-KO1S9E!s7-LO1S9F!s7-MO1S9G!s7-N!u-0O!s40P!s40QO1Q1s!zZ%3!s$aS9HQ1rg01RhS9Ig01SoS9J!&Zb%2:Q9GO4Q1rQ9IQ!s=%4e!s=$F!s=3a!s=$E!s=3\!s=$D!s=3X!s=$C!s=3R!s=$B!s=3N!s=$A!s=3J!s=$@!s=3E!s=$?!s=3>!s=$>!s=3:!s=$;!s=35!s=$:!s=31Q2:!'%T%sQ9I!wF?S9KQ90!w|$!&k$1!&w&U!s%~!s%@T!#4O<!s$wS9L!s,%MO!&nC7GQ!sG$!sB423Q!sY7!&JD&!sB84!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=%!&ve$!s$c!t+$yQ3|!s/&42!s/'6!s/';!s/'?!s/'F!s/'K!s/'O!s/'S!s/'Y!s/']!s/'b!s/'f!s/'iQ1sQ3y!#5~@NO3!sM$9!tv$yO2O1Q9N!s9'!s%%:Q1CO2Q3qO2Q3!%l5$9S9OQ2vQ2g!&zr$U6S9PQ2Y!'@\$2S9QQ3<Q!s9,Q!sU$O4S9RO2Q1DQ9Qg01V@Q1oQ8~Q91Q1{Q92Q93g01WBQ96!#Cz$g01XOS9SQ1CQ94O2Q8|O5Q!'Al&8Q9RO3dQ2iQ2!'E$%Q96O1S9TO2f4f3f2f1f0OLg01XoS9UQ1>!s%$Xg01YIS9VQ1pfA!&{1/?!&{159Wg01ZOQ9OO1S9Xf0!'>Y%6Q15O1S9Y!#KQ$g01[TS9Zf0g01\\g01]eQ3=g01^nO2Q9XO2O2Q3}O3S9[Q!'Ao'2f!vP$\Q1EfCf1O2O3!#Mf$i2H1rpB112H!u%%`2S9]Q1of@Q9WQ9OO4g01a7S9^!#HX$b;S9_p,2fxfAQ98f@Q99O5Q!s:'!'@R&!uE$c=!uE&`O2O1g01d@S9aQ9Wf@g01eH!sD&bO3!sk$!#MX$O2i2I1RpB012IO2Q!vp-Q!vk%B!vk0@!vk7cQ!va,9YQ!v%+!ux%D!ux/!us+Q!un%AQ9c!un$Q!ui$!uP+BQ98fA!ud:cQ!uZ%Q9aQ9cfAQ!uK4!uF%!uD,9UQ1B!s%$X!t72DQ98fC!sc$S9d!s=+1Q97Q1<fBO2f0!t%&!y8$!xR'1!'Gu+4BO1S9e!'HV$9fO!'_p$!'X4'9gO3S9h!v;&!#RA$9Zf0Q1rQ9YQ2z!s/&9f!s/&!t#+3YO!'Hv$!s?4U!s?+sQ9Y!'K5'9iO3S9j!zR+k!t~,3!zR%lQ1EfF!s2%m!zU,J2rg!wa$J!zV%fLS9ng01gTS9o!&Mq%C!xQ%=Q!'Qc%AfDf0O1Q3NQ1@O1S9pO3O1!sD,2f1O1Q!s<%S9q!xn-:!wk%O2i2K2M'!ws$KO2i2L2R!s4%L!w=$!zE/D!zE0B!zE7r!zE=!ub,!z?3CQ9r!z?0d!z-5r!z-/rfC!z-5!tv,E!tv0C!tv7sQ9Xf1!tv6!wc$G!|=?DQ9s!|=7EQ98fD!|=11!u5's!u5/sfD!u53!|5GHQ98fG!|5&t!|54F!|52!{U+!zA+!uS%J!z8%u!uV0J!sR$nQ!z$+G!z$4H!z$$!yx&!yb9!y\'!yV-!wX%G!wX0E!'5P59Xf3!wU51Ef6f1O2Q!t}2!wU-GQ1pfH!t-0F!x`7v!wz0!v],4!wi'v!wi/vfG!wi4!tj57!#`O$EfK!yG?HQ1pfI!tp0G!tp7w!yl7IQ98fH!yl15!u%'w!u%/wfH!u%1!yjGLQ98fK!yj&x!yj4J!yjJN!uv4!yg4K!yg4L!ygY!wI19!wI'M!wI?KQ1pfL!wI0J!wI7y!wI0!v-,8!w8'y!w8/yfK!w82!t?+LQ1pfM!t?0K!t?7z!xb7MQ98fL!xb19!tP'z!tP/zfL!tP/!x`GPQ98fO!x`&{!x`4N!x`JR!x`EO!x`4P!x`Y!vp$NQ1pfO!vp0M!#3N6!vm-!uT,<Q!']y'P!si0N!w[7|!w%/|fO!w%1!vl0QQ98fP!vl&}!s=+=Q1LfOO1g01haS9~Q!s%FfPQ5Fg01idS:0Q2:fOO2O3Q6>Q!s5$!&e@$Q1EfQ!#?k%5S!#@}$:1!v[&3Q6Q!sS;1GQ4V!#@@%S:2!sX,d!sX?W!sX+3!sX,w!sX>11!t5$!s]+4!s]+7;!t7?C!sX+5!sX,N!t7BB!t7-6!s],a!t7?`!sX+7!sX,t!t7A1H!t7-8!s]+88!t7?9!sX+9!sX,K!t7BO!t7-:!s],^!s]>3Z!sX+;!sX,p!sX>95!sX+<!sX+!{D%S:=!#x1'!{O&!{;1!|S&Q!|S0O!|S6:>!'fo%Q9aQ:>fPQ9K!|S;RQ98fQ!|S%:?!s=+>Q1LfPO1Q!|NJQQ5F!um%fP!|I:RQ!|;@RQ!|$@RQ!{m@RQ!{U@RQ!{B@RQ!{&@RQ!zo@RQ!zW@RQ!zD@RQ!z+@RQ!yq@RQ!y^,S:!#R}$!#8h&ef0O1Q:=g01jaS:A!#:=CTQ98fS!#;B0!#::&R!#::IV!#::DS!#::3T!#::Rf>Q:A!u=;SQ98fR!u=1?!u=&Q!#R-:?Q9fO2Q9gO3S:B!uR31EfA!#@{&U!uX5S:C!u[3R!u[4S!u[-S:D!u^@Q:@Q2x!uN&!}M0!u=%PO2Q!x\+!u>0>!u>,!u;6@!u;'T!wmEQQ:@!u92R!wn/!s<'!#3%JS!#3%+R!#3%9T!#3%@T!#3%@T!#3%@T!#3%@T!#3%@T!#3%@T!#3%@T!#3%@T!#3%@T!#3%@T!#3%,S:E!#3+5T!#3+'S:Ff1O4!x2&!z?5g01k;S:GQ16!+$z$6f1O1!yx'6f2O1f1!{A%DQ1CQ5\f3f2O2!s/%!yj$S:H!s~%!sI,!%'H$!s/$0!u;$!ss%3O1!sA$!zE&S:IQ:H!sB&4O1!t$$!sB&g01kY!#d'%3f0n20!$-&&12!s-%0i2M2b!|N%Mi2N2b!'tA$N!s+$=Q!uJ4:I!uo$M!s+$N!s+$=f0!vP$FQ1<Q96!#=?%JQ9T!$6#%96O!+,#&!v{%:J!uO$!sV$TO2O3dO4i2O1HpB212OS:K!}3'!sz,Q1K!s2%O2dO3Q9TO3S:Lg01l=Q1=Q:JQ1=!#7@2f0!#7?2@Q1LfR!#=8$!xc&F!#={%S:MO3i2P1b!ur$PQ:KQ:LQ2n!t#$T!t,5Uf0fT!t,1AQ1LfS!#>?LT!~<,SO2S:NO3S:O!~B6U!~B+S:PO3S:Q!~H6U!~H+S:RO3S:S!~N6U!~N+S:!vb$U!~T6U!~T+S:VO3S:W!~Z6U!~Z+S:XO3S:Y!~`6U!~`+S:ZO3S:[!~f6U!~f+S:\O3S:]!~l6U!~l+S:^O3S:_!~r6U!~r+S:`O3S:a!~x6U!~x+S:bO3S:c!~~6U!~~+S:dO3S:e!#3%5U!#3%,f!#D['!yV%f2Q:Jf0O6!#>n3:J!zU':MO3f0i2Q3Hms!{c$!$G'$OQ9Tf0O!$Ba$Og01lY!#:H'!#G<$9e!{z'5Q9e!{z&YeS:gO2S:h!#Fw+R!#Fw/P!#Fw4g01m7Q9HQ:g!uA$1Q9gf:Q:gO!'Hb$=Q9g!+6/,:h!#;m$2xQ!#>0$!#=\5!{eKR!{e,QO2S:iO3S:j!{e6S!{e-kO3S:l!{e6S!{e-mO3S:n!{e6S!{e-oO3S:p!{e6S!{e-qO3S:r!{e6S!{e-sO3S:t!{e6S!{e-uO3S:v!{e6S!{e-wO3S:x!{e6S!{e-yO3S:z!{e6S!{e-{O3S:|!{e6S!{e-}O3S:~!{e6S!{e,;0O3S;1!{e6S!{e,;2O3O3S;3!y:$D!#@v/!|I&f!#<29S;4O2S;5O2f0!ym$CQ;5!#Bb$f9f1g01n<f1Q9iQ9jQ2if0O5O2i2R2Hr!|x$!#t6$HQ2xQ;3Q;4g01oHS;6p!+M[%fRQ;1Q4xQ;2Q!s<0:~Q8\Q;0!s<2|Q8IQ:}!s<2zQ86Q:{!s<2xQ7rQ:y!s<2vQ7_Q:w!s<2tQ7LQ:u!s<2rQ79Q:s!s<2pQ6uQ:q!s<2nQ6bQ:o!s<2lQ6OQ:m!s<2jQ6<Q:k!s<0fRQ5BQ:ig020e!}f-O!$Vb%Q1!$R1?!$JT@2Q3HQ!'^Q'!$JE@!t7$YQ1RQ64!'Bn$;7Q6!']v$126f0!'I?+1S;8!$Iy,8!s^$bQ5BO2e!u+e!'YQ%a!u+O66Q64!ty'Q!tl6!'UX&9SQ1@Q:iO2O1O2S;9Q1V!u+$YQ;9Q1`O2eO9!w@k!'>l'!u:H;7Q6K!u:?bQ6<!w$h!'9^%!w$QL!w$D6<!w$-k!w$':!w$-:!w$tT!w$S^!w$BO!w$iX!w$V_!w$EO!w$-m!w$';!w$-;!w$tg!w$Sq!w$Bb!w$ik!w$Vr!w$Eb!w$-o!w$'<!w$-<!w$tz!w$R75!w$Bu!w$i~!w$U7!#7-D6u!w$-q!w$'=!w$-=!w$s!&Pd'!w$LH!w$A79!w$h!&KV%!w$QI!w$D79!w$-s!w$'>!w$->!w$tQ!w$S[!w$BL!w$i!#?2U7\!w$EL!w$-u!w$'?!w$-?!w$td!w$Sn!w$B_!w$ih!w$Vo!w$E_!w$-w!w$'@!w$-@!w$tw!w$R82!w$Br!w$i{!w$U83!w$Er!w$-y!w$'A!w$-A!w$s!%b\'!w$LE!w$A86!w$h!%]N%!w$QF!w$D86!w$-{!w$'B!w$-B!w$tN!w$SX!w$BI!w$iR!w$VY!w$EI!w$-}!w$'C!w$-C!w$ta!w$Sk!w$B\!w$ie!w$Vl!w$E\!w$,;0!w$'D!w$-D!w$s!+BU'!w$Lx!w$A4x!w$ir!w$Vy!w$D4x!w$-2!w$'E!w$-E!w$,=Q:Dg0222S;FQ:f!#`U$f1Q;FQ:dQ:cQ8^!s4&bQ:aQ8K!s4&`Q:_Q88!s4&^Q:]Q7t!s4&\Q:[Q7a!s4&ZQ:YQ7N!s4&XQ:WQ7;!s4&VQ:UQ6w!s4&TQ:SQ6d!s4&RQ:QQ6Q!s4&PQ:OQ6>!s4&NfTQ5Ff1f0O5!s$;!vU$!$~_&4O4O4i2S4G10'!vL$S!s:'T4__rc!s:$T!sT$Qi2U4Hinv!s4$U!+,O$n211100001012!#v^%!sF$Oi2V3Hf!#c+$V!sSEW3H!$Q@%W!sSC!s+$L!sL'0!sL-12:000i2X1e!u/$Xi2Y4Hsok!s4$Yi2Z3Hfb!s3$Zi2[3Hv!s3%[i2\5Hpin!#nF$\i2]4Hsc!z,%]i2^3Hs!v%%^i2_3Cs!+m2$_i2`4Hmap!t`$`i2a4Hra!zW%ai2b3Hr!+,#$bi2c2G!s?%ci2d2G!#y`$di2e3G1!s?%ei2f3G1!s@%fi2g2!sd&gi2h1M!s1$h!s+$Io").
Qed.

  (* [comment removed for export] *)
  Ltac regs_via3 HfrD Hfr3 :=
    repeat match goal with |- _ /\ _ => split end;
    try (rewrite HfrD by reflexivity);
    first [ assumption
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
          | match goal with |- ?G => idtac "REGS3 LEFT" G end ].

  (* [comment removed for export] *)
  Definition pinsB : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (20, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 36%nat); (25, EVar 40%nat); (10, ELit 1)].

  (* [comment removed for export] *)
  (** E9z step 3 (      ): the scalar store of wbits (ISLayout field 10, + 56, 4 bytes) *)
  Lemma is6_upd_wbits_h : forall mem S p s {h : Z} val,
    is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
    is6_scalars (wbytes mem (zw (S + 68)) (Z_to_le_bytes 4 val)) S p (iset_head (iset_wbits s val) h).
  Proof using.
    intros mem S p s h val H HS0 HS1. rewrite is6_scalars_isl in *.
    exact (fields_write_field s6u_segs mem S _ _ isl_SIZE 10 68 4%nat val H eq_refl
             ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
  Qed.

  (* E12 follow-up (      ): head_ok's first case; the second and head_ok are InflA_Head3c's *)
  Lemma head_ok0 : forall s c r1 R M, is_wbits s = 0 ->
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    (((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601 ->
    ir_hold r1 mod 2 ^ 4 = 8 -> ~ 15 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 -> (is_wbits s = 0 \/ ~ is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) ->
    let len := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 in
    let r2 := irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4) in
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) 1) (if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE))
                         (icset_adler c 1) (irset_bits (irset_hold r2 0) 0))) R' M' pc'.
  Proof using C.
    intros s c r1 R M W0 Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV M8 BW BW2 len r2. open_hje HJ.
    rewrite (proj2 (Z.eqb_eq _ _) W0). cbv iota.
    { (* wbits = 0 *)
      open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
      assert (Hwb24 : 0 <= is_wbits s < 24) by (clear - Hwb; lia).
      change (@id Prop (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)) in Hwb. clear BW2.
      assert (WN0 : cv_WN v = 0) by (destruct Xwbits as (_ & [E | (E & _)]); [exact E | exfalso; rewrite W0 in E; clear - E; lia]).
      assert (Hlen8 : 8 <= len <= 23) by (subst len; clear - BW; pose proof (Z.mod_pos_bound (ir_hold r1 / 2 ^ 4) (2 ^ 4) ltac:(lia)); lia).
      assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
      pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
      pose proof (is6_wbits_h _ _ _ _ Msc) as C56.
      assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw1 : (Z.land (is_wrap s) 1 =? 0) = false) by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
      pose proof (mod31_cell M Mrod : cell s6u_segs M (0 + AddrU.a_inflate_10) 8 595056260442243601) as Crod.
      unfold head_B. cbn [w_s w_c w_r].
      assert (Hhx : 0 <= hx (ir_hold r1) < 2 ^ 57).
      { unfold hx. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)).
        assert (0 <= ir_hold r1 / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). lia. }
      assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
      assert (Hm4' : 0 <= ir_hold r1 mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
      assert (BW' : ~ 7 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) by (clear - BW; lia).
      (* [comment removed for export] *)
      hide_disj17.
      arm_symexP hje_pins ilS 60%nat [true; false; false; false; false; true; false]
        [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (EVar 46%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: try match goal with |- ?G => idtac "LEFTA" G end.
      set (k := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) in *.
      assert (Edm : zaluw ALU_SLL 256 k = 2 ^ len).
      { rewrite zaluw_sll_small; [| lia | clear - Hm4; lia | clear - BW' Hm4; assert (2 ^ k <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia); lia].
        subst len. change 256 with (2 ^ 8). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      rewrite Edm in Hms1.
      (* E9z step 3 (      ): wbits = 0: `sw a3, 56(s11)`, wbits := len, before the flags / dmax stores *)
      set (MW := wbytes M (zw (cv_S v + 68)) (Z_to_le_bytes 4 len)).
      lazymatch type of Hms1 with msteps _ _ (mkst _ _ (wbytes (wbytes (wbytes M ?a0 ?b0) _ _) _ _) _) =>
        assert (Eb0 : b0 = Z_to_le_bytes 4 len) by (subst len k; f_equal; rewrite ?Z.mod_small by lia; lia);
        rewrite Eb0 in Hms1; change (wbytes M a0 (Z_to_le_bytes 4 len)) with MW in Hms1 end.
      assert (HMW : LMEM v (mkW (iset_wbits s len) c r1) MW).
      { apply (LMEM_store_scalar v C s c r1 _ M 68 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_wbits_h M (cv_S v) _ s len Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      set (MA1 := wbytes MW (zw (cv_S v + 28)) (Z_to_le_bytes 4 0)) in *.
      set (MA := wbytes MA1 (zw (cv_S v + 32)) (Z_to_le_bytes 4 (2 ^ len))) in *.
      set (sA := iset_dmax (iset_flags (iset_wbits s len) 0) (2 ^ len)).
      assert (HMA1 : LMEM v (mkW (iset_flags (iset_wbits s len) 0) c r1) MA1).
      { apply (LMEM_store_scalar v C (iset_wbits s len) c r1 _ MW 28 _ HMW); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_flags_h MW (cv_S v) _ (iset_wbits s len) 0 (lm_sc _ _ _ HMW)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HMA : LMEM v (mkW sA c r1) MA).
      { apply (LMEM_store_scalar v C _ c r1 _ MA1 32 _ HMA1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_dmax_h MA1 (cv_S v) _ _ _ (lm_sc _ _ _ HMA1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      (* [comment removed for export] *)
      symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
      assert (A2 : getr R1 2 = zw (cv_sp v - 256)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
      assert (HmapA : mapped MA (cv_sp v - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH)) by (subst MA MA1; apply mapped_wbytes; apply mapped_wbytes; exact (lm_map_f _ _ _ HMW)).
      destruct (adler_null6 R1 MA (addr! (AddrU.f_inflate + 0x2388)) A11 A12 A1 A2 ltac:(lia) ltac:(reflexivity) HmapA) as (R2 & MA' & Hms2 & B10 & Hfr2 & HagA & HgA).
      assert (HMA' : LMEM v (mkW sA c r1) MA') by (exact (LMEM_agree_scratch v C sA c r1 MA MA' HMA Hput HagA HgA)).
      (* [comment removed for export] *)
      pose proof HMA' as HMA''. clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
      clear Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb.
      open_lmem HMA''. open_frame Mfr. unfold mapped in *.
      assert (B2 : getr R2 2 = zw (cv_sp v - 256)) by (rewrite (Hfr2 (2%bv : reg) eq_refl); exact A2).
      assert (B27 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl), (Hfr1 (8%bv : reg) eq_refl); exact G27).
      assert (B8 : getr R2 18 = zw (cv_ZP v)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G8).
      assert (B9 : getr R2 9 = zw (cv_P0 v + ir_put r1)) by (rewrite (Hfr2 (9%bv : reg) eq_refl), (Hfr1 (9%bv : reg) eq_refl); exact G9).
      assert (B19 : getr R2 20 = zw (cv_I0 v + ir_next r1)) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact G19).
      assert (B26 : getr R2 27 = zw (ir_have r1)) by (rewrite (Hfr2 (27%bv : reg) eq_refl), (Hfr1 (27%bv : reg) eq_refl); exact G26).
      assert (B22 : getr R2 25 = zw (ir_hold r1)) by (rewrite (Hfr2 (25%bv : reg) eq_refl), (Hfr1 (25%bv : reg) eq_refl); exact G22).
      assert (B3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
      assert (B4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
      clear HR1.
      rewrite bit13_exec by exact Rhold64.
      (* [comment removed for export] *)
      set (m := if negb (0 <=? szwrap 64 (ir_hold r1 * 2 ^ 50)) then DICTID else TYPE).
      assert (Hm : (0 <= szwrap 64 (ir_hold r1 * 2 ^ 50) /\ m = TYPE) \/ (szwrap 64 (ir_hold r1 * 2 ^ 50) < 0 /\ m = DICTID)).
      { subst m. destruct (Z.leb_spec 0 (szwrap 64 (ir_hold r1 * 2 ^ 50))); [left | right]; split; try reflexivity; lia. }
      assert (HB : exists R3,
        msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom)
               (mkst R3 (Z_to_bv 64 pc6_disp)
                  (wbytes (wbytes (wbytes MA' (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)) s6u_rom)
        /\ getr R3 1 = zw 16209 /\ getr R3 13 = zw (cv_ZP v) /\ getr R3 11 = zw (cv_flush v)
        /\ getr R3 25 = zw 0 /\ getr R3 19 = zw 0 /\ getr R3 26 = zw (cv_I0 v + ir_next r1) /\ getr R3 23 = zw (ir_have r1)
        /\ (forall rg, reg_in rg [10; 25; 19; 26; 23; 11; 13; 1]%bv = false -> getr R3 rg = getr R2 rg)).
      { destruct Hm as [[Hs ->] | [Hs ->]].
        - hide_disj17. arm_symexP (@nil (Z * expr)) ilS 30%nat [true]
            [RVal (EVar 35%nat); RVal (ELit 16209)]
            pinsB (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
            (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- ?G => idtac "LEFTB1" G end.
          exists R3. split; [by_run Hms3|].
          symex_reg HR3 (1%bv : reg) as Q1. symex_reg HR3 (13%bv : reg) as Q13. symex_reg HR3 (11%bv : reg) as Q11.
          symex_reg HR3 (25%bv : reg) as Q22. symex_reg HR3 (19%bv : reg) as Q18. symex_reg HR3 (26%bv : reg) as Q25. symex_reg HR3 (23%bv : reg) as Q24.
          repeat match goal with |- _ /\ _ => split end; try assumption. fr_weak Hfr3.
        - hide_disj17. arm_symexP (@nil (Z * expr)) ilS 30%nat [false]
            [RVal (EVar 35%nat); RVal (ELit 16209)]
            pinsB (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
            (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- ?G => idtac "LEFTB2" G end.
          exists R3. split; [by_run Hms3|].
          symex_reg HR3 (1%bv : reg) as Q1. symex_reg HR3 (13%bv : reg) as Q13. symex_reg HR3 (11%bv : reg) as Q11.
          symex_reg HR3 (25%bv : reg) as Q22. symex_reg HR3 (19%bv : reg) as Q18. symex_reg HR3 (26%bv : reg) as Q25. symex_reg HR3 (23%bv : reg) as Q24.
          repeat match goal with |- _ /\ _ => split end; try assumption. fr_weak Hfr3. }
      clear Hm. destruct HB as (R3 & Hms3 & Q1 & Q13 & Q11 & Q22 & Q18 & Q25 & Q24 & Hfr3).
      set (MB1 := wbytes MA' (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) in *.
      set (MB2 := wbytes MB1 (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) in *.
      set (MB := wbytes MB2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)) in *.
      set (r3 := mkIR (ir_next r1) (ir_have r1) (ir_put r1) (ir_left r1) 0 0 (ir_in r1) (ir_out r1) (ir_ret r1)).
      set (c' := icset_adler c 1).
      set (s' := iset_mode (iset_check (iset_flags (iset_dmax (iset_wbits s len) (2 ^ len)) 0) 1) m).
      assert (HMB1 : LMEM v (mkW (iset_check sA 1) c r3) MB1).
      { apply (LMEM_regs v (iset_check sA 1) c r1 c r3); [| reflexivity ..].
        apply (LMEM_store_scalar v C sA c r1 _ MA' 40 _ HMA'); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_check_h MA' (cv_S v) _ sA 1 (lm_sc _ _ _ HMA')); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HMB2 : LMEM v (mkW (iset_check sA 1) c' r3) MB2) by (exact (LMEM_store_adler v C _ c r3 MB1 1 HMB1 Hput)).
      assert (HMB : LMEM v (mkW s' c' r3) MB).
      { replace s' with (iset_mode (iset_check sA 1) m) by (subst s' sA; destruct s; reflexivity).
        apply (LMEM_store_scalar v C _ c' r3 _ MB2 8 _ HMB2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h MB2 (cv_S v) _ _ m (lm_sc _ _ _ HMB2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (Hmv : m = TYPE \/ m = DICTID) by (subst m; destruct (0 <=? _); [left | right]; reflexivity).
      (* [comment removed for export] *)
      assert (Q2 : getr R3 2 = zw (cv_sp v - 256)) by (rewrite (Hfr3 (2%bv : reg) eq_refl); exact B2).
      assert (Q27 : getr R3 8 = zw (cv_S v)) by (rewrite (Hfr3 (8%bv : reg) eq_refl); exact B27).
      assert (Hsm : is_mode s' = m) by (subst s'; destruct s; reflexivity).
      assert (Hrange : HEAD <= is_mode s' <= HEAD + 30) by (rewrite Hsm; clear - Hmv; destruct Hmv as [E|E]; rewrite E; cbv [HEAD TYPE DICTID]; lia).
      destruct (disp6u v s' c' r3 R3 MB C HMB Q2 Q27 Hrange) as (R' & Hms4 & G26' & HfrD).
      pose proof (icset_adler_facts c 1) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      exists R', MB, (arm6_pc (is_mode s')).
      split.
      { eapply msteps_trans; [| exact Hms4]. eapply msteps_trans; [| exact Hms3].
        eapply msteps_trans; [| exact Hms2]. subst MA MA1. by_run Hms1. }
      replace (irset_bits (irset_hold r2 0) 0) with r3 by (subst r2 r3; reflexivity).
      cbn [arm_post]. split; [reflexivity|]. split; [| split].
      - split; [exact HMB|]. split.
        { subst MB MB2 MB1. apply (RETC_regs v (mkW s c r1)); [| reflexivity].
          do 3 (apply (RETC_other _ C); [| solve [cbn; lia] | solve [cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia] | solve [retc_disj] ]).
          apply (RETC_agree_scratch v C _ MA MA'); [| exact HagA]. subst MA MA1 MW. retc_tower C HRC. }
        split.
        + unfold LX; cbn [w_s w_c w_r]. subst s' c' r3. rewrite E9. cbn [ir_in ir_ret].
          replace (is_wrap (iset_mode _ m)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode _ m)) with len by (destruct s; reflexivity).
          replace (is_flags (iset_mode _ m)) with 0 by (destruct s; reflexivity).
          replace (is_mode (iset_mode _ m)) with m by (destruct s; reflexivity).
          replace (is_havedict (iset_mode _ m)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj _ (conj (conj (or_intror Hlen8) (or_introl WN0)) (conj _ (conj (or_introl eq_refl) (conj Xin (conj Xret (conj Xmsg (conj Xhd (conj _ _)))))))));
            [clear - Hw; destruct Hw as [E|[E|[E|E]]]; rewrite E; [left; left; right | right; right; left | left; left; left | right; right; right; right]; reflexivity
            | destruct Hmv as [-> | ->]; live_mode_tac | destruct Hmv as [-> | ->]; bk_side | destruct Hmv as [-> | ->]; fg_side].
        + unfold LREG_arm. split; [| split].
          * unfold LFIX, INF_FRAME. regs_via3 HfrD Hfr3.
          * unfold LVARS; cbn [w_r r3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. regs_via3 HfrD Hfr3.
          * intros _; exact G26'.
      - subst s'. split; [destruct s; reflexivity | split; [destruct s; reflexivity |]].
        cbn [w_s]. rewrite W0. reflexivity.
      - subst MB MB2 MB1 r3. cbn [ir_put].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_trans v (ir_put r1) (ir_put r1) (ir_put r1) M MA MA'); [| exact (MFRAME_of_scratch (ir_put r1) MA MA' HagA HgA)].
        subst MA MA1 MW.
        do 3 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
        apply MFRAME_refl.
    }
  Qed.
End HeadBody.
End FXG.
End InflA_Head2.
