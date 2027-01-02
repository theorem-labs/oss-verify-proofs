(* AU port of the 11-15 text D17b/Both/D6A/Lmatch6aC.v (md5         ): module paths and names by the port rules; image
   literals by AddrAU name. Proof using pins: 9. Speed edits are proof only; closed types compared with the pre-speed
   text. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                    (ASan longest_match,          ): part C of the walk for LmatchApi6a.longest_match_run6aF:
   the compare loop over its rounds (+0x270 to +0x4f8), the length and the best test (+0x4f8 to +0x518 or +0x55c),
   the next chain entry (+0x55c to +0x1dc or, past the lookahead clamp, +0x61c) and the epilogue (+0x61c to ra).
   D6U/Lmatch6u_run's cmp_loop / x1_step / next_step / exit_step, on the ASan code (part B has the rest).
   r1 (unit-d, with part A's S17 fix): the Zify override Local, so it does not reach the files that require this one. *)
(* BOTH twin (                       ; start bytes: the ASan text above,                            ): the same parts
   on the both code (both-patched.dis          l.111483-      ):
   - the compare loop f + 0x334 -> the length's entry f + 0x5fc, a0 = W + scan';
   - x1: f + 0x5fc -> f + 0x618: len = 258 - (strend - scan') in t0 (UBSan's 32/64-bit agreement and the spilled
     flag at sp - 120);
   - x2: f + 0x618 -> the next chain entry f + 0x6a4 (no longer match; or a longer one below nice: match_start := cur,
     best_len := len, the new scan_end1 / scan_end) or the exit f + 0x77c (a longer one reaching nice);
   - next: f + 0x6a4 -> the chain loop's head f + 0x25c or the exit f + 0x77c: cur := prev[cur & w_mask] (UBSan: the
     wrap, the null and the 2-alignment of the address), the limit test,               ;
   - the epilogue f + 0x77c -> ra: a0 := min(best_len, lookahead), ra and s0 - s11 back from the frame. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Lmatch6u_run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import LmatchApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Lmatch6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Lmatch6aB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Lmatch6aCh.   (*                   helper split: next_stepA_a by next_stepA_a_h *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Lmatch6aC () := KReplay.lz_vm "#$O;C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z00I<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23D6A9Lmatch6aA3svA00C!t%w5LINVaC>!t%uC3FXG4Walk6svA_ok!vy25Logic2eq!uPz2a1C!x^@;bv_unsignedC8!tPZ8PropExec4getrK!ywD!{4>1Z!{,/!vB-4True0!uDB4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!x883and00!s^<2le!uq@1!s`>t!t\=pow!uk_6MemRel9!s7$_out!zIx3LFa!ttf4cell!ton6Segs6a8s6a_segs!w+=addK!#5o:3nat!zw4!sE2!{\A3!~^z8!s~z9!y;ya18!t#{!u${20!t#{1!t#{2!t#{3!t#{4!t#{5!t#{6!t#{7!#A:xnicevC:!t%Z8ZlibSpec6zmodel<DeflateState<ds_lookahead!#8Re6mapped!u~n4DS6a9ds6a_SIZEC!#=r7notK!#G@B2!#Cg9x00I!uo[4LibA5ExecF7mstepsF00!#C3emkst!#<8t7s6a_rom!#Gu~lk6clampA!#Kp;4bool00!z'_9!#D:$Tac6reg_in!xk<4lis!#>=>!sF%1K!t{A2!z486eq_ind!sB88!sB%_r!~px6lma_hiC;!t&h7LayoutA:HIGHMEM_LO!u+n;!u+%Api6a:LM_FRAME6a!v6x8lma_look!t+x7lma_ret!~>\5Hoare6ret_ok!#ME@7Z_to_bv!#Fr;4land!sD<7add_0_r!#N/i4zw_uC4!t;&9micromega9SatDivModCZ_div_nonneg!s,&!tK_8DS!zT%6p_pre!u~=3div!t7h8p_windo!#Pi<>pow_pos!uU&I!#Rj<!#Pu<:pow!v='!#=gj6ZIface7arr_len!#>gx9ds!v>C3mul!tKy7ds!xt$!#V}72eq01!#9d;:comparison!w]>7!sL%eI!{J5:ZM!s1';!s\%!uM$!#_q=!#9J$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE4!sIE2!sIE!u,E3Op2!#>Z>!v<$1!v{<8B!um&C!yl@CZ!sT$Checker_sound!#?vA1!sxA=!sx0C!z$<4fi!#9:=8ltb_spec!y5<8BoolSpec!|h>3ltb!uD,5Lists7ListDef6Forall02I!#K?^!#:E$8sidecond!#E0`!st+c_denot!#E|h3mk!#L#2!#\p,app!t5jF0'K!vio5K!#>~ie!}J%!tjo1K!#rE?5Instr;branch_!uDe!tN46!#S4e<cell_read_a!#gk<6modulo!sF=of_n!sf>9mod_small!~i6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#M`8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#5o;3na!#=[H8!sJF5!#:FH3!sMI5!#;_D7!#Wgd3rdn!#rKjed!#ZyC1!#~1:?!s<26BvBase=bytes_le_to_Z!#:=B1!#9Ge9scs!#9Hn=!tj%_o!}c$!#G>73and!u2a!t=,7pins!#{j4!#?~,prod!#_/]!#8~60K!t<A1!|KF3!zDkvv!vhi8vb_goals!tgj3vf!xRj8f!thf!yI-rg!su$!#Cbe6region00K!srm!~3g7fla!#Zi$!#8V:snd!t6f6sok!t5@fs!#3]i8!w{&!xr]!#j0,6acc_in!sqg<rng_acc_litZ!#S_?!xF`7!v#%F7accs_ok!srg8run_accs!#k<~lk4lmEa!xsi4RVal!sqi6RFresh!ssi;entry_state!{r<6length!x$g<symexF!#T@%!}}e9sym!u4%01!#Moo3!stp1!#7Xfs!wr$!#>O`!vU5!#U1f3run!$@r=N00!#k`@5bv_eq!#94freg!#3kb!w5+_reg!#=Ojchanged!stjsr_pins!u\f5sr_i!#<>ginv!w?i4s_pc!snf9mem!#J=d!vF+_log!#jJ9x01!#zO;tra!woh6sr_getC3!|V%7tactics<f_equal_help!#=[?3!z:i:!#~[$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Local Ltac symex_read_hook ::= first [ sh_rd | lma_cells_rd ].

(** * The chain count's arithmetic and the walk's fuel: D6U/Lmatch6u_run's, restated outside any section (U's copies
    sit in its Walk section and take its section facts, which lia's terms capture) *)
Lemma lmA_mod64_32 : forall a, (a mod 2 ^ 64) mod 2 ^ 32 = a mod 2 ^ 32.
Proof.
  intros a. rewrite (Z.mod_eq a (2 ^ 64)) by lia.
  replace (a - 2 ^ 64 * (a / 2 ^ 64)) with (a + (- (2 ^ 32 * (a / 2 ^ 64))) * 2 ^ 32) by lia.
  apply Z_mod_plus_full.
Qed.

Lemma szw32_decA : forall c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 c mod 2 ^ 64 + -1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (c - 1)).
Proof.
  intros c.
  rewrite <- (szwrap_mod 32 (szwrap 32 c mod 2 ^ 64 + -1)) by lia.
  rewrite <- (szwrap_mod 32 (wrap32 (c - 1))) by lia. f_equal.
  rewrite wrap32_mod, Z.mod_mod by lia.
  rewrite Z.add_mod by lia. rewrite lmA_mod64_32, szwrap32_mod. rewrite <- Z.add_mod by lia.
  first [reflexivity | f_equal; lia].
Qed.

Lemma szw32_zeroA : forall d, 0 <= d < 2 ^ 32 ->
  (d = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 d mod 2 ^ 64 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 d = 0) /\
  (d <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 d mod 2 ^ 64 <> 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 d <> 0).
Proof.
  intros d Hd. split; intros Hz.
  - subst d. split; reflexivity.
  - destruct (Z_lt_le_dec d (2 ^ 31)) as [Hl|Hl].
    + rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. lia.
    + assert (E : szwrap 32 d = d - 2 ^ 32).
      { rewrite <- (szwrap32_small (d - 2 ^ 32)) by lia.
        rewrite <- (szwrap_mod 32 d) by lia. rewrite <- (szwrap_mod 32 (d - 2 ^ 32)) by lia. f_equal.
        replace (d - 2 ^ 32) with (d + (-1) * 2 ^ 32) by lia. rewrite Z_mod_plus_full. reflexivity. }
      assert (E2 : (d - 2 ^ 32) mod 2 ^ 64 = d - 2 ^ 32 + 2 ^ 64).
      { replace (d - 2 ^ 32) with ((d - 2 ^ 32 + 2 ^ 64) + (-1) * 2 ^ 64) at 1 by lia.
        rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
      rewrite E, E2. lia.
Qed.

Lemma lm_fuel_geA : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.lm_fuel c).
Proof.
  intros c Hc. unfold lm_fuel. destruct (Z.eqb_spec c 0) as [E|E]; cbv beta iota.
  - rewrite positive_nat_Z. lia.
  - rewrite Z2Nat.id by lia. lia.
Qed.

Lemma lm_fuel_posA : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat 0 -> False.
Proof. intros c Hc. destruct (Z.eqb_spec c 0); intros Hf; cbv beta iota in Hf; lia. Qed.

Lemma lm_fuel_nextA : forall c c' n, 0 <= c < 2 ^ 32 -> 1 <= c' -> c' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (c - 1) ->
  (if c =? 0 then 4294967296 else c) <= Z.of_nat (Datatypes.S n) ->
  (if c' =? 0 then 4294967296 else c') <= Z.of_nat n.
Proof.
  intros c c' n Hc H1 -> Hf. rewrite Nat2Z.inj_succ in Hf.
  assert (H : wrap32 (c - 1) <= Z.of_nat n).
  { rewrite wrap32_mod. revert Hf. destruct (Z.eqb_spec c 0) as [E|E]; intros Hf; cbv beta iota in Hf.
    - subst c. change ((0 - 1) mod 2 ^ 32) with 4294967295. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.eqb_spec (wrap32 (c - 1)) 0); [lia | exact H].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (mem : word -> option byte) (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.LMA RNG mem S sp p ds ra.
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation w := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window ds).
Local Abbreviation pv := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev ds).
Local Abbreviation WL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window ds)).
Local Abbreviation PL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev ds)).
Local Abbreviation strstart := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart ds).
Local Abbreviation strend := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart ds + 258).
Local Abbreviation LINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.LINVa mem S sp ds).

Let Hwb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_wb _ _ _ _ _ _ _ HA.
Let Hpb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_pb _ _ _ _ _ _ _ HA.
Let HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_S _ _ _ _ _ _ _ HA.
Let HW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_W _ _ _ _ _ _ _ HA.
Let HPV := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_PV _ _ _ _ _ _ _ HA.
Let Hstr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_str _ _ _ _ _ _ _ HA.
Let Hwm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_wm _ _ _ _ _ _ _ HA.
Let HRF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.HRFb RNG mem S sp p ds ra HA.
Let HRS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.HRSb RNG mem S sp p ds ra HA.
Let HRW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.HRWb RNG mem S sp p ds ra HA.
Let HRP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.HRPb RNG mem S sp p ds ra HA.
Let HRI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.HRIb RNG mem S sp p ds ra HA.
Let HRSd := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.HRSdb RNG mem S sp p ds ra HA.
Let HRWd := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.HRWdb RNG mem S sp p ds ra HA.
Let HRPd := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.HRPdb RNG mem S sp p ds ra HA.

Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [ solve [ clear - RNG; lma_div_lia ] | lma_div_lia ] ].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p] => acc_div HRPd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p] => acc_div HRWd
      | _ => acc_div HRSd
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p] => acc_by HRP
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p] => acc_by HRW
      | context [S] => acc_by HRS
      | _ => acc_by HRI
      end
  end.

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb w | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb_range pv x.
(* before the run tactics: an Ltac names a Let only if it is already bound (else it takes the global wb_get) *)
Let wb_get : forall i, 0 <= i < WL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb w i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get w i := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_get w Hwb.
Let pb_get : forall i, 0 <= i < PL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb pv i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv i := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb_get pv Hpb.

Local Ltac side_closer :=
  first [ assumption
        | solve [ sh_rd ]
        | solve [ rewrite Z.mod_small by lia; sh_rd ]
        | solve [ symexF_acc ]
        | solve [ sh_sep ]
        | solve [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_ubs_ptr_off; lia ]
        | solve [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aB.lma_ubs_ptr_offB; lia ]
        (* an address through sext32: the wrap and the mod first *)
        | solve [ lma_szw_small; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?Z.mod_small by lia;
                   first [ sh_rd | symexF_acc | sh_sep | lia | lma_ubs | (unfold F1 in *; symex_read_auto) ] ]
        | unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ]
                | solve [ lma_ubs ] ] ].

Local Ltac via1 Ha H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.

(** * The compare loop over its rounds: f + 0x334 to the length's entry (f + 0x5fc), a0 = W + scan' *)
Lemma cmp_loopA : forall n regs m ms sv k cur,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + cur) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-3) ->
  0 <= k <= 248 -> (256 - k) mod 8 = 0 -> 256 - k <= 8 * Z.of_nat n -> 0 <= cur < strstart ->
  let scan' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.lm_cmp_loop n w (strstart + k + 2) (cur + k + 2) strend in
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x5fc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + scan')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 14; 16; 19; 25; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HA.
  induction n as [|n IH]; intros regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hmod Hfuel Hcur; [lia|].
  destruct (cmp_roundA RNG mem S sp p ds ra HA regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur)
    as (R1 & sc' & mt' & ok & Hck & Hms1 & HC & HX & Hfr1).
  pose proof (lm_cmpk_bound _ _ _ _ _ _ _ Hck) as Hb. change (Z.of_nat 8) with 8 in Hb.
  cbn zeta. cbn [lm_cmp_loop]. rewrite Hck.
  destruct ok.
  - destruct (lm_cmpk_true _ _ _ _ _ _ Hck) as [-> ->]. change (Z.of_nat 8) with 8 in *.
    destruct (Z_lt_le_dec (strstart + k + 2 + 8) strend) as [L|L].
    + rewrite (proj2 (Z.ltb_lt _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      pose proof (HC eq_refl) as A25.
      assert (Hm8 : (256 - k - 8) mod 8 = 0) by (rewrite Zminus_mod, Hmod; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Lmatch6u_run.mod8_pos_ge (256 - k - 8) ltac:(lia) Hm8) as Hk8.
      destruct (IH R1 m ms sv (k + 8) cur HI ltac:(via1 Hfr1 H1) A25 ltac:(via1 Hfr1 H15)
                  ltac:(via1 Hfr1 H17) ltac:(via1 Hfr1 H21) ltac:(via1 Hfr1 H22) ltac:(lia)
                  ltac:(replace (256 - (k + 8)) with (256 - k - 8) by lia; exact Hm8)
                  ltac:(lia) Hcur)
        as (R2 & Hms2 & B10 & Hfr2).
      replace (strstart + (k + 8) + 2) with (strstart + k + 2 + 8) in * by lia.
      replace (cur + (k + 8) + 2) with (cur + k + 2 + 8) in * by lia.
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact B10|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + rewrite (proj2 (Z.ltb_ge _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      exists R1. split; [exact Hms1|]. split; [exact (HX eq_refl) | exact Hfr1].
  - cbn [andb] in Hms1, HX.
    exists R1. split; [exact Hms1|]. split; [exact (HX eq_refl) | exact Hfr1].
Qed.

(** * x1: the length, f + 0x5fc to the best test f + 0x618: t0 = 258 - (strend - scan') *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_acc_pre :=   (*                     obF_acc up to its per-goal `try symexF_acc` *)
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Definition lmNa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [(0%nat, 256); (1%nat, 65536)] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c))]
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.AV (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAnd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41)) 1)) 0 2 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAnd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41))].

Local Ltac nrunA dirs cur chain limit Hpv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
  symexF s6a_segs lmNa 30%nat dirs
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)]
      [(11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35)]
      [(33%nat, 2 ^ 31); (35%nat, 2 ^ 64); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] NoRegions
      [0; cur; 0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain mod 2 ^ 64; 0; 0; 0; 0; PV; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds; limit] NoVals
      F1 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x6a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms;
  try first [ solve [ unfold F1 in *; rewrite ?Hpv; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia ]
        | side_closer
        | lazymatch goal with Hms' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R' _ _ _) |- _ =>
            let A := fresh "A" in let B := fresh "B" in
            exists R'; split; [exact Hms'|];
            symex_reg HR (11%bv : reg) as A; unfold F1 in A; rewrite Hpv in A;
            symex_reg HR (9%bv : reg) as B;
            split; [exact A|]; split; [rewrite B; first [assumption | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_mod _)]|];
            lma_fr_weak Hfr
          end ]
  end.
(*             (proof only): nrunA_open = nrunA with symexF_open and without its try-first tail; nrunA_side = that tail's
   side alternatives (what nrunA applies to each assert's leftovers); nrunA_main = its main alternative (the main goal) *)
Local Ltac nrunA_open dirs cur chain limit Hpv :=
  let R := fresh "R" in let HR := fresh "nrunA_HR" in let Hfr := fresh "nrunA_Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
  symexF_open s6a_segs lmNa 30%nat dirs
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)]
      [(11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35)]
      [(33%nat, 2 ^ 31); (35%nat, 2 ^ 64); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] NoRegions
      [0; cur; 0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain mod 2 ^ 64; 0; 0; 0; 0; PV; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds; limit] NoVals
      F1 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x6a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac nrunA_side Hpv :=
  try first [ solve [ unfold F1 in *; rewrite ?Hpv; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia ]
        | side_closer ].
Local Ltac nrunA_main HR Hfr Hpv :=
  lazymatch goal with Hms' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R' _ _ _) |- _ =>
            let A := fresh "A" in let B := fresh "B" in
            exists R'; split; [exact Hms'|];
            symex_reg HR (11%bv : reg) as A; unfold F1 in A; rewrite Hpv in A;
            symex_reg HR (9%bv : reg) as B;
            split; [exact A|]; split; [rewrite B; first [assumption | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_mod _)]|];
            lma_fr_weak Hfr
          end.

Lemma next_stepA_a : forall regs m ms sv cur chain limit,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw PV ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw limit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain) ->
  0 <= cur < 2 ^ 31 -> 0 <= chain < 2 ^ 32 -> 0 <= limit < 2 ^ 31 ->
  limit < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv (Z.land cur (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1) = 0 -> let cur' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv (Z.land cur (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds)) in
  let cont := (limit <? cur') && negb (Z.eqb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1)) 0) in
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x6a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if cont then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (if limit <? cur' then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1) else chain))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [9; 10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HPV HRP HRPd HS HW Hstr Hwm pb_get.
  intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aCh.next_stepA_a_h; eassumption.
Qed.

Lemma next_stepA_b : forall regs m ms sv cur chain limit,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw PV ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw limit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain) ->
  0 <= cur < 2 ^ 31 -> 0 <= chain < 2 ^ 32 -> 0 <= limit < 2 ^ 31 ->
  limit < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv (Z.land cur (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1) <> 0 -> let cur' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv (Z.land cur (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds)) in
  let cont := (limit <? cur') && negb (Z.eqb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1)) 0) in
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x6a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if cont then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (if limit <? cur' then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1) else chain))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [9; 10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HPV HRP HRPd HS HW Hstr Hwm pb_get.
  intros regs m ms sv cur chain limit HI H11 H28 H7 H17 H30 H9 Hcur Hch Hlim CC0.
  pose proof (LINV_prev RNG mem S sp p ds ra HA m ms sv HI) as Hcp.
  destruct (LINV_shz RNG mem S sp p ds ra HA m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < PL) => pb_range pv j) as Hpr.
  pose proof (lma_aP _ _ _ _ _ _ _ HA) as AP. unfold amem_rng, SHB, HIGHMEM_LO in AP.
  pose proof (lma_PV2 _ _ _ _ _ _ _ HA) as HPV2. pose proof HPV as HPV'.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hidx : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (pb_get (Z.land cur (ds_w_mask ds)) Hidx) as Hpv.
  pose proof (pb_range pv (Z.land cur (ds_w_mask ds))) as Hcr.
  assert (H9m : getr regs 9 = zw (szwrap 32 chain mod 2 ^ 64)) by (rewrite zw_mod; exact H9).
  pose proof (Z.mod_pos_bound (szwrap 32 chain) (2 ^ 64) ltac:(lia)) as Hvm.
  pose proof (szw32_zeroA (wrap32 (chain - 1)) (wrap32_range (chain - 1))) as Hsz.
  assert (Hdec64 : szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1) mod 2 ^ 64
                   = szwrap 32 (wrap32 (chain - 1)) mod 2 ^ 64) by (rewrite szw32_decA; reflexivity).
  assert (Hdec9 : zw (szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1)) = zw (szwrap 32 (wrap32 (chain - 1))))
    by (rewrite szw32_decA; reflexivity).
  clear HI ZS ZW wb_get Hwb HS HW Hstr.
  cbn zeta.
  destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [C1|C1]; cbn [andb negb]; [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [C2|C2]; cbn [negb]|].
  - exfalso; first [ clear - CC0 C1; lia | clear - CC0 C1 C2; lia ].
  - nrunA_open [false; false; false; false; false; false; true] cur chain limit Hpv.
    6: (obF_acc; nrunA_side Hpv). 5: L1SymSplitE1.l1sx_cut_sok. 6: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    5: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 4: (L1SymSplitE1.l1sx_ob_fb; nrunA_side Hpv).
    3: (L1SymSplitE1.l1sx_ob_vb; nrunA_side Hpv). 2: (L1SymSplitE1.l1sx_ob_pins; nrunA_side Hpv).
    1: L1SymSplitE1.l1sx_cut_sc. 9: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    8: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 7: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    6: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 5: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    4: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 3: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    2: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 1: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    nrunA_main nrunA_HR nrunA_Hfr Hpv.
  - exfalso; first [ clear - CC0 C1; lia | clear - CC0 C1 C2; lia ].
Qed.

Lemma next_stepA_c : forall regs m ms sv cur chain limit,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw PV ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw limit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain) ->
  0 <= cur < 2 ^ 31 -> 0 <= chain < 2 ^ 32 -> 0 <= limit < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv (Z.land cur (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds)) <= limit -> let cur' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv (Z.land cur (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds)) in
  let cont := (limit <? cur') && negb (Z.eqb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1)) 0) in
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x6a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if cont then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (if limit <? cur' then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1) else chain))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [9; 10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HPV HRP HRPd HS HW Hstr Hwm pb_get.
  intros regs m ms sv cur chain limit HI H11 H28 H7 H17 H30 H9 Hcur Hch Hlim CC0.
  pose proof (LINV_prev RNG mem S sp p ds ra HA m ms sv HI) as Hcp.
  destruct (LINV_shz RNG mem S sp p ds ra HA m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < PL) => pb_range pv j) as Hpr.
  pose proof (lma_aP _ _ _ _ _ _ _ HA) as AP. unfold amem_rng, SHB, HIGHMEM_LO in AP.
  pose proof (lma_PV2 _ _ _ _ _ _ _ HA) as HPV2. pose proof HPV as HPV'.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hidx : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (pb_get (Z.land cur (ds_w_mask ds)) Hidx) as Hpv.
  pose proof (pb_range pv (Z.land cur (ds_w_mask ds))) as Hcr.
  assert (H9m : getr regs 9 = zw (szwrap 32 chain mod 2 ^ 64)) by (rewrite zw_mod; exact H9).
  pose proof (Z.mod_pos_bound (szwrap 32 chain) (2 ^ 64) ltac:(lia)) as Hvm.
  pose proof (szw32_zeroA (wrap32 (chain - 1)) (wrap32_range (chain - 1))) as Hsz.
  assert (Hdec64 : szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1) mod 2 ^ 64
                   = szwrap 32 (wrap32 (chain - 1)) mod 2 ^ 64) by (rewrite szw32_decA; reflexivity).
  assert (Hdec9 : zw (szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1)) = zw (szwrap 32 (wrap32 (chain - 1))))
    by (rewrite szw32_decA; reflexivity).
  clear HI ZS ZW wb_get Hwb HS HW Hstr.
  cbn zeta.
  destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [C1|C1]; cbn [andb negb]; [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [C2|C2]; cbn [negb]|].
  - exfalso; first [ clear - CC0 C1; lia | clear - CC0 C1 C2; lia ].
  - exfalso; first [ clear - CC0 C1; lia | clear - CC0 C1 C2; lia ].
  - nrunA_open [false; false; false; false; false; true] cur chain limit Hpv.
    6: (obF_acc; nrunA_side Hpv). 5: L1SymSplitE1.l1sx_cut_sok. 6: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    5: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 4: (L1SymSplitE1.l1sx_ob_fb; nrunA_side Hpv).
    3: (L1SymSplitE1.l1sx_ob_vb; nrunA_side Hpv). 2: (L1SymSplitE1.l1sx_ob_pins; nrunA_side Hpv).
    1: L1SymSplitE1.l1sx_cut_sc. 8: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    7: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 6: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    5: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 4: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    3: (L1SymSplitE1.l1sx_go; nrunA_side Hpv). 2: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    1: (L1SymSplitE1.l1sx_go; nrunA_side Hpv).
    nrunA_main nrunA_HR nrunA_Hfr Hpv.
Qed.

Lemma next_stepA : forall regs m ms sv cur chain limit,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw PV ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw limit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain) ->
  0 <= cur < 2 ^ 31 -> 0 <= chain < 2 ^ 32 -> 0 <= limit < 2 ^ 31 ->
  let cur' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv (Z.land cur (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds)) in
  let cont := (limit <? cur') && negb (Z.eqb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1)) 0) in
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x6a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if cont then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (if limit <? cur' then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1) else chain))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [9; 10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HPV HRP HRPd HS HW Hstr Hwm pb_get.
  intros regs m ms sv cur chain limit HI H11 H28 H7 H17 H30 H9 Hcur Hch Hlim.
  destruct (Z_lt_le_dec limit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get pv (Z.land cur (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds)))) as [C|C]; [destruct (Z.eq_dec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1)) 0) as [E|E]|]; [exact (next_stepA_a regs m ms sv cur chain limit HI H11 H28 H7 H17 H30 H9 Hcur Hch Hlim (conj C E)) | exact (next_stepA_b regs m ms sv cur chain limit HI H11 H28 H7 H17 H30 H9 Hcur Hch Hlim (conj C E)) | exact (next_stepA_c regs m ms sv cur chain limit HI H11 H28 H7 H17 H30 H9 Hcur Hch Hlim C)].
Qed.

(** * The epilogue: f + 0x77c to ra, a0 := min(best_len, lookahead), ra and s0 - s11 back from the frame *)
Definition lmX1a : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [(0%nat, 256); (1%nat, 65536)] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x618))] [].

Lemma x1_stepA : forall regs m ms sv sc,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + sc) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + strstart + 258) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 160) ->
  strstart + 2 <= sc <= strstart + 258 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x5fc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x618)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sc - strstart)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 10; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HRF HS HW Hstr.
  intros regs m ms sv sc HI H10 H31 H2 Hsc.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cfl & _).
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  pose proof HW as HW'. pose proof Hstr as Hstr'.
  clear HI pb_get Hpb HPV Hwm.
  (let R := fresh "R" in let HR := fresh "x1_HR" in let Hfr := fresh "x1_Hfr" in let Hms := fresh "Hms" in
   symexF_open s6a_segs lmX1a 20%nat [false; false]
     [RVal (ELit 1)]
     [(10, EAdd (EVar 36) (EVar 46)); (31, EAdd (EAdd (EVar 36) (EVar 37)) (ELit 258));
      (2, EAdd (EVar 45) (ELit (-160)))]
     [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1); (46%nat, 2 ^ 31)]
     NoRegions
     [S; 0; 0; 0; W; strstart; 0; 0; 0; 0; 0; 0; 0; sp; sc] NoVals F1 F0' RNG
     (mkst regs ((waddr! (AddrAU.f_longest_match + 0x5fc)) : word) m s6a_rom) R HR Hfr Hms).
  6: (obF_acc; try first [ side_closer ]). 5: (L1SymSplitE1.l1sx_ob_sok; try first [ side_closer ]). 4: (L1SymSplitE1.l1sx_ob_fb; try first [ side_closer ]).
  3: (L1SymSplitE1.l1sx_ob_vb; try first [ side_closer ]). 2: (L1SymSplitE1.l1sx_ob_pins; try first [ side_closer ]). 1: (L1SymSplitE1.l1sx_ob_sc; try first [ side_closer ]).
  lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
      exists R'; split; [exact Hms'|];
      split; [ let A := fresh "A" in symex_reg x1_HR (5%bv : reg) as A; rewrite A;
               first [ lma_zw_solve | f_equal; lma_szw_small; lia | lma_szw_small; f_equal; lia ] |];
      lma_fr_weak x1_Hfr
  end.
Qed.

(** * x2: the best test f + 0x618: no longer match (to f + 0x6a4), or match_start := cur and then the nice break (to
    the exit f + 0x77c, best_len := len) or the new scan_end1 / scan_end (to f + 0x6a4) *)
Definition lmX2a : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [(0%nat, 256); (1%nat, 65536)] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x6a4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c))]
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.AV (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37))) 0 1 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.AV (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37))) 0 1 0
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1))))].

(*                    (proof only): the symexF open-assert block below is copied WORD FOR WORD from the placed AU
   D17b/DUAU/Tr2/D6A/InitBlk6a.v (         , =            's ASan InitBlk6a ed.2 block); run_open / scm are this
   text's own run with symexF_open and the match run puts after symexF. *)
(*             (     /     , proof only;                   /       ): the OPEN-ASSERT split for E1/SymEx2F's symexF,
   as       's                  (placed) does it for SymEx2Tac's symex. symexF_open = SymEx2F.symexF WORD FOR WORD with
   its six side-condition asserts LEFT OPEN as goals 1-6 (scs, pins, vb, fb, rg, acc) and the main branch (symexF_sound,
   R HR Hfr Hms) finished in the same sentence. Asserts 1-5 are SymEx2's scs_denot / pins_ok / vb_goals / fb_goals /
   rg_goals, so L1SymSplitE1's l1sx_ob_* (= symexF's branch tactics word for word) close them; obF_acc = symexF's acc
   branch word for word. run_open = this text's run with symexF_open; scm = the match run puts after symexF, applied to
   each assert's leftover goals in the same context symexF would. *)
Local Ltac x2runA dirs cur best len nice :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
  symexF s6a_segs lmX2a 40%nat dirs
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 176)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)]
    [(5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37)); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
     (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-160)))]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (43%nat, 259);
     (45%nat, 2 ^ 63 + 1); (46%nat, 259)]
    NoRegions
    [S; cur; best; 0; W; strstart; 0; 0; 0; 0; 0; nice; 0; sp; len] NoVals F1 F0' RNG
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x618)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms;
  try first
    [ side_closer
    | lazymatch goal with Hms' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R' _ _ _) |- _ =>
        let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
        exists R'; split; [first [exact Hms' | lazymatch type of Hms' with ?T => fail 20 "X2-HMS" T end]|];
        first [ symex_reg HR (12%bv : reg) as A | fail 20 "X2-SYMREG12" ];
        split; [rewrite A; first [lma_zw_solve | lazymatch type of A with ?T => fail 20 "X2-A12" T end]|];
        split; [ first [ intros; discriminate
                       | intros _ _; symex_reg HR (8%bv : reg) as B; symex_reg HR (20%bv : reg) as C;
                         unfold F1 in B, C;
                         first [ rewrite wb_get in B by lia
                               | lazymatch type of B with ?T => fail 20 "X2-B-WBGET" T end ];
                         first [ rewrite wb_get in C by lia
                               | lazymatch type of C with ?T => fail 20 "X2-C-WBGET" T end ];
                         split; [ rewrite B; first [ lma_zw_solve | do 2 f_equal; lia
                                                   | lazymatch goal with |- ?G => fail 20 "X2-B-EQ" G end ]
                                | rewrite C; first [ lma_zw_solve | do 2 f_equal; lia
                                                   | lazymatch goal with |- ?G => fail 20 "X2-C-EQ" G end ] ] ] |];
        split; [ first [ intros; discriminate | let r := fresh "r" in intros _ r; apply Hfr; reflexivity ] |];
        lma_fr_weak Hfr
      end ]
  end.
(*             (proof only): x2runA_open = x2runA with symexF_open and without its try-first tail; x2runA_side = that tail's
   side alternatives (what x2runA applies to each assert's leftovers); x2runA_main = its main alternative (the main goal) *)
Local Ltac x2runA_open dirs cur best len nice :=
  let R := fresh "R" in let HR := fresh "x2runA_HR" in let Hfr := fresh "x2runA_Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
  symexF_open s6a_segs lmX2a 40%nat dirs
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 176)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)]
    [(5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37)); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
     (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-160)))]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (43%nat, 259);
     (45%nat, 2 ^ 63 + 1); (46%nat, 259)]
    NoRegions
    [S; cur; best; 0; W; strstart; 0; 0; 0; 0; 0; nice; 0; sp; len] NoVals F1 F0' RNG
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x618)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac x2runA_side :=
  try first [ side_closer ].
Local Ltac x2runA_main HR Hfr :=
  lazymatch goal with Hms' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R' _ _ _) |- _ =>
        let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
        exists R'; split; [first [exact Hms' | lazymatch type of Hms' with ?T => fail 20 "X2-HMS" T end]|];
        first [ symex_reg HR (12%bv : reg) as A | fail 20 "X2-SYMREG12" ];
        split; [rewrite A; first [lma_zw_solve | lazymatch type of A with ?T => fail 20 "X2-A12" T end]|];
        split; [ first [ intros; discriminate
                       | intros _ _; symex_reg HR (8%bv : reg) as B; symex_reg HR (20%bv : reg) as C;
                         unfold F1 in B, C;
                         first [ rewrite wb_get in B by lia
                               | lazymatch type of B with ?T => fail 20 "X2-B-WBGET" T end ];
                         first [ rewrite wb_get in C by lia
                               | lazymatch type of C with ?T => fail 20 "X2-C-WBGET" T end ];
                         split; [ rewrite B; first [ lma_zw_solve | do 2 f_equal; lia
                                                   | lazymatch goal with |- ?G => fail 20 "X2-B-EQ" G end ]
                                | rewrite C; first [ lma_zw_solve | do 2 f_equal; lia
                                                   | lazymatch goal with |- ?G => fail 20 "X2-C-EQ" G end ] ] ] |];
        split; [ first [ intros; discriminate | let r := fresh "r" in intros _ r; apply Hfr; reflexivity ] |];
        lma_fr_weak Hfr
      end.

Lemma x2_stepA : forall regs m ms sv cur best len,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw best -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + strstart) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 160) ->
  0 <= cur < 2 ^ 31 -> 0 <= best <= 258 -> 2 <= len <= 258 ->
  let nice := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.nicev ds in
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x618)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if (best <? len) && (nice <=? len) then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word)
                   else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x6a4)) : word))
                  (if best <? len then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 176)) (Z_to_le_bytes 4 cur) else m) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if best <? len then len else best)
    /\ ((best <? len) = true -> (nice <=? len) = false ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get w (strstart + len - 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get w (strstart + len)))
    (* no longer match: the best test's branch is taken at once, no register is written *)
    /\ ((best <? len) = false -> forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [8; 10; 12; 14; 15; 16; 20]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HPV HRF HRS HRSd HRW HRWd HS HW Hstr wb_get.
  intros regs m ms sv cur best len HI H5 H12 H11 H1 H17 H2 Hcur Hbest Hlen nice.
  pose proof (LINV_win RNG mem S sp p ds ra HA m ms sv HI) as Hcw.
  destruct (LINV_shz RNG mem S sp p ds ra HA m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  destruct HI as (Hag & Hms0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cn & Cfl & Clk & Cmp
                  & Hm1 & Hm2 & Hgr).
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  pose proof (lma_look _ _ _ _ _ _ _ HA) as Hlook. pose proof (lma_nice _ _ _ _ _ _ _ HA) as Hnice.
  pose proof (lma_dspS _ _ _ _ _ _ _ HA) as DspS. unfold LM_FRAME6a in DspS.
  pose proof (lma_dSW _ _ _ _ _ _ _ HA) as DSW.
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as ASf. pose proof (lma_aW _ _ _ _ _ _ _ HA) as AWf.
  pose proof HW as HW'. pose proof Hstr as Hstr'. pose proof HS as HS'.
  (* BOTH: match_start's shadow check reads S's shadow: S's range, unfolded, for sh_rd *)
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS. unfold amem_rng, SHB, HIGHMEM_LO in AS.
  assert (Hnv : 0 <= nice <= 258)
    by (unfold nice, nicev; destruct (Z.ltb_spec (ds_lookahead ds) (ds_nice_match ds)); lia).
  unfold mapped in Hm1, Hm2. unfold ds6a_SIZE in *.
  (* BOTH: x2 reads match_start's shadow byte (the store's check), so ZS stays *)
  clear ZP pb_get Hpb HPV Hwm.
  destruct (Z.ltb_spec best len) as [C0|C0]; cbn [andb].
  - destruct (Z.leb_spec nice len) as [C1|C1].
    + x2runA_open [false; false; true] cur best len nice.
      6: (obF_acc; x2runA_side). 5: (L1SymSplitE1.l1sx_ob_sok; x2runA_side).
      4: (L1SymSplitE1.l1sx_ob_fb; x2runA_side). 3: (L1SymSplitE1.l1sx_ob_vb; x2runA_side).
      2: (L1SymSplitE1.l1sx_ob_pins; x2runA_side). 1: (L1SymSplitE1.l1sx_ob_sc; x2runA_side).
      x2runA_main x2runA_HR x2runA_Hfr.
    + x2runA_open [false; false; false; false; false; false; false; false; false] cur best len nice.
      6: (obF_acc; x2runA_side). 5: L1SymSplitE1.l1sx_cut_sok. 11: (L1SymSplitE1.l1sx_go; x2runA_side).
      10: (L1SymSplitE1.l1sx_go; x2runA_side). 9: (L1SymSplitE1.l1sx_go; x2runA_side).
      8: (L1SymSplitE1.l1sx_go; x2runA_side). 7: (L1SymSplitE1.l1sx_go; x2runA_side).
      6: (L1SymSplitE1.l1sx_go; x2runA_side). 5: (L1SymSplitE1.l1sx_go; x2runA_side).
      4: (L1SymSplitE1.l1sx_ob_fb; x2runA_side). 3: (L1SymSplitE1.l1sx_ob_vb; x2runA_side).
      2: (L1SymSplitE1.l1sx_ob_pins; x2runA_side). 1: L1SymSplitE1.l1sx_cut_sc.
      20: (L1SymSplitE1.l1sx_go; x2runA_side). 19: (L1SymSplitE1.l1sx_go; x2runA_side).
      18: (L1SymSplitE1.l1sx_go; x2runA_side). 17: (L1SymSplitE1.l1sx_go; x2runA_side).
      16: (L1SymSplitE1.l1sx_go; x2runA_side). 15: (L1SymSplitE1.l1sx_go; x2runA_side).
      14: (L1SymSplitE1.l1sx_go; x2runA_side). 13: (L1SymSplitE1.l1sx_go; x2runA_side).
      12: (L1SymSplitE1.l1sx_go; x2runA_side). 11: (L1SymSplitE1.l1sx_go; x2runA_side).
      10: (L1SymSplitE1.l1sx_go; x2runA_side). 9: (L1SymSplitE1.l1sx_go; x2runA_side).
      8: (L1SymSplitE1.l1sx_go; x2runA_side). 7: (L1SymSplitE1.l1sx_go; x2runA_side).
      6: (L1SymSplitE1.l1sx_go; x2runA_side). 5: (L1SymSplitE1.l1sx_go; x2runA_side).
      4: (L1SymSplitE1.l1sx_go; x2runA_side). 3: (L1SymSplitE1.l1sx_go; x2runA_side).
      2: (L1SymSplitE1.l1sx_go; x2runA_side). 1: (L1SymSplitE1.l1sx_go; x2runA_side).
      x2runA_main x2runA_HR x2runA_Hfr.
  - x2runA_open [true] cur best len nice.
    6: (obF_acc; x2runA_side). 5: (L1SymSplitE1.l1sx_ob_sok; x2runA_side). 4: (L1SymSplitE1.l1sx_ob_fb; x2runA_side).
    3: (L1SymSplitE1.l1sx_ob_vb; x2runA_side). 2: (L1SymSplitE1.l1sx_ob_pins; x2runA_side).
    1: (L1SymSplitE1.l1sx_ob_sc; x2runA_side).
    x2runA_main x2runA_HR x2runA_Hfr.
Qed.

(** * The next chain entry: cur := prev[cur & wmask] behind its shadow byte (UBSan: the address's wrap, null and
    2-alignment), the limit test, the chain count (s1, 32-bit), to the chain loop's head (f + 0x25c) or the exit
    (f + 0x77c) *)
Definition clampA (b : Z) : Z := if b <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead ds then b else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead ds.

Definition svA_ok (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.svA) : Prop :=
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a1 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a8 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a9 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a18 sv < 2 ^ 64
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a19 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a20 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a21 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a22 sv < 2 ^ 64
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a23 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a24 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a25 sv < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a26 sv < 2 ^ 64
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a27 sv < 2 ^ 64.

Lemma svA_of_ok : forall regs, svA_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.svA_of regs).
Proof using .
  intros regs. unfold svA_ok, svA_of; cbn [a1 a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27].
  repeat split; apply u64_range.
Qed.

Definition lmEa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [(0%nat, 256); (1%nat, 65536)] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46%nat] [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c))] [].

Local Ltac erunA dirs resv sv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
  symexF s6a_segs lmEa 30%nat dirs
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh]
    [(12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45)]
    [(34%nat, 2 ^ 31); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63)]
    NoRegions
    [0; 0; resv; 0; 0; 0; 0; 0; 0; 0; 0; 0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead ds; sp - 160]
    [bv_unsigned ra; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a8 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a9 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a18 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a19 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a20 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a21 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a22 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a23 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a24 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a25 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a26 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a27 sv]
    F1 F0' RNG
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms;
  try first
  [ side_closer
  | lazymatch goal with Hms' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R' _ _ _) |- _ =>
      let A := fresh "A" in
      exists R'; split; [exact Hms'|];
      repeat lazymatch goal with
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' ?r = _ /\ _ =>
            split; [ symex_reg HR r as A; rewrite A; first [ lma_zw_solve | unfold clampA; lma_zw_solve
                                                           | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; reflexivity ] |]
        end;
      lma_fr_weak Hfr
    end ]
  end.
(*             (proof only): erunA_open = erunA with symexF_open and without its try-first tail; erunA_side = that tail's
   side alternatives (what erunA applies to each assert's leftovers); erunA_main = its main alternative (the main goal) *)
Local Ltac erunA_open dirs resv sv :=
  let R := fresh "R" in let HR := fresh "erunA_HR" in let Hfr := fresh "erunA_Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
  symexF_open s6a_segs lmEa 30%nat dirs
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RFresh]
    [(12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45)]
    [(34%nat, 2 ^ 31); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63)]
    NoRegions
    [0; 0; resv; 0; 0; 0; 0; 0; 0; 0; 0; 0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead ds; sp - 160]
    [bv_unsigned ra; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a8 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a9 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a18 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a19 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a20 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a21 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a22 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a23 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a24 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a25 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a26 sv; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a27 sv]
    F1 F0' RNG
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac erunA_side :=
  try first [ side_closer ].
Local Ltac erunA_main HR Hfr :=
  lazymatch goal with Hms' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R' _ _ _) |- _ =>
      let A := fresh "A" in
      exists R'; split; [exact Hms'|];
      repeat lazymatch goal with
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' ?r = _ /\ _ =>
            split; [ symex_reg HR r as A; rewrite A; first [ lma_zw_solve | unfold clampA; lma_zw_solve
                                                           | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; reflexivity ] |]
        end;
      lma_fr_weak Hfr
    end.

Lemma exit_stepA : forall regs m ms sv resv,
  LINV m ms sv -> svA_ok sv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a1 sv = bv_unsigned ra ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw resv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 160) -> 0 <= resv < 2 ^ 31 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (clampA resv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a1 sv)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a8 sv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a9 sv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a18 sv)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a19 sv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a20 sv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a21 sv)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a22 sv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a23 sv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a24 sv)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a25 sv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a26 sv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.a27 sv)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 2; 8; 9; 10; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HRF.
  ltac2:(KReplay.run1z (kr_t_Lmatch6aC ()) [] "#5DZp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3nS1Bg004LQ!s-$5gp,3memp,1Sp,2spp,2dsf3f2f1O7g007Bf2O1g008gS1C!s[%9AS1Df3!s=$:YS1EQ1<p,2raO2S1FO3Q1C!t_%;CS1Gf7g00<JS1HQ!ui$<mS1I!uZ'1!u]+JO1S1KO1S1Lg00=KS1Mg00=gS1NQ15Q1LO2dO3O2g00>JS1Of3O1!t9'Q1Gf8Q!t/$Q!t&&!s|&PQ1MQ!sh&P!sh&Q1Og00?TS1Q!ui$Q!t],!s%+!wg$RO1S1SO1S1TO1S1UO1S1VO1S1WO2S1XO1S1YO3g00@1S1Zg00@LS1[g00@hS1\f5!t{$AFS1]f5g00AbS1^Q1P!t>$1!s%-!tz&_O1S1`O1S1aO1S1bO2S1cO2O2Q!t'$B?S1dg00CL!ws+O2S1e!x/%f9O3!sN%DeS1fg00EmS1gf9g00GHS1hp,1S!u`41!u`&iO1S1j!tU%kO1O1O2S1lg00GeS1mQ!s%'g00HDS1n!sO%oO1S1pO1S1qf8O5Q1ZQ1fQ1gf9Q1h!tn$g00HcS1r!zL$S1sO2S1tQ!sw-Q1qO1S1uO1S1vO1S1wO1S1xQ1Df7O1!sz8Q1rQ!{p%yO2S1zQ1xg00IAS1{!sZA2Q!yu%|O1S1}O2S1~!sb%JYS20!sbA:O1S21O2S22!sZ%L1S23!sZATO1S24O2S25!sZ%MJS26!trD|O1S27O1S28O2S29!sb%NcS2:!sbD!s%%_!x/$1S2;O1S2<O2S2=!sl%P<S2>!slA!sZ$?O2S2@!sZ%QUS2A!tHJ1Q1!u0$BO1S2C!tS%DO1S2EO2S2F!sw%RnS2G!swAUO1S2HO2S2I!sZ%TGS2J!sZAkO1S2KO2S2L!sZ%U`S2M!u/C!w0%NO1S2OO2S2P!sb%W9S2Q!ukMJO1S2RO1S2S!uk%!xj$UO2S2V!sw%XRS2W!t[D!wC$X!}4$2Y!s_%YkS2Zp,2ds!t[H`!xj'[!sl%\Q1x!~T$3!seB!tI$]O1S2^O2S2_!tL%[FS2`!tLM1!#9m%!tQ%a!tQ%b!tQ$l!se$g00\iS2cf9Q1XQ1WO3Q1ZQ2cf9p,1Sg00^3S2dO3!#95$_MS2eQ1CQ1A!#5;%0O1g00_fS2fQ1@O1S2gO3O1S2hQ!sP'f;f1O1Q!s?%!#;>$i201xpB1120O2!s$Ig00`HS2iQ1>!s%$Zg00`bS2jQ1gp,3RNGg00b0S2kp,2fxf<Q1HQ1<!#9A6!v6%2!#8>,2Q1V!vE'!s$5S2lQ1MO3S2mf;g00c7S2nO5Q!t9'0p,2raf;Q2nO5O4!w[$!#;K&0!#;K,RO1!sn&oO2S2p!#;=$dQS2qf!wl%3!sb<3!sb+rO2S2sQ1OQ1Df9!s]B8O1S2t!s`&uO2S2v!s`${!s`C2B!t?+wO2S2xQ1OQ20!s]DC!s]+yO2S2z!s]$3!tvD1!t?$S2{!se+|O2S2}!se$6!seDS!s]+~O2S30!s]$:!tDF1RO1!sb'31O2S32!sb$>!sbDj!s]+3O2S34!s]$A!tAGiO1S35!se+6O2S37!se$G!seD|!s]+8O2S39!s]$J!tDGK!u_-:O2S3;!sb$M!x@D!vz+3<O2S3=!s]$Q!x@G!vz/>O2S3?!sb$W!sbAP!sX&@O2Q1Op,2spO1O3S3AQ16Q15O1S3BQ1Cg00f6S3!s-$VS3Df0g00gcS3EQ3BQ2rQ!s/%3@!s/&2u!s/'w!s/'o!s/&!tH&L!tH&F!sF'y!s/'|!s/'~!s|'1!s/'3!s/'6!s/'8!s/':!s/'<!s/'>g00hCS3GQ3BO1O3!s$5S3H!s51IO2g00hcS3JO3S3K!vP,2f!zo$LQ1Gf>f1O2O3!#6\&11rpB1121!#6TBi221RpB0122O2f5Q1dQ!#F>';!wh&fQ1gf<Q1lQ1qf;!#9k-<Q1tQ!#DK$:!#:,0<Q1z!s@${!s@6~Q1xQ20!s@522!s@$3!s@65!s@$6!s@69!s@$:!s@6=!s@$>!s@6@!s@$A!s@6F!s@$G!s@6I!s@$J!s@6L!s@$M!s@6P!s@$Q!s@6V!s@$W!s@6Y!s@$!#?H6<Q!#>|;<Q2_!s^$`!s^9!#>1-Q2cf<!#>+1<p,1SQ!#>#%Q!#=S->!#=S3!#=NP!tU,=!yY&<!tj/=!yY,;!u+1=!yY,!s@5!yY'!s@4!yY+!s@5!yY'!s@5!yY'!s@5!yY'!s@5!yY'!s@5!yY'!s@5!yY'!s@5!yY'!s@5!yY'!s@5!yY'!s@5!yY==!yY==!yY?=!yY5=!yY2=!yY<?!yY`Q!#Cz,Q!#Cu,!#B]'@Q2mf?Q!#Bq6?!#Bq32pQ1OQ2qf<!#9z2!#B2'=!s@4!#Aj&!s@5!#AM&!s@5!#A0&!s@5!#@c&!s@4!#@F'!s@5!#?|&!s@5!#?_&!s@5!#?:&!s@5!#>u&!s@5!#>S&!s@5!#>6&!s@5!#=l&!s@-3AQ3BQ!#:K'!#:B$B!#:B-!#:=H!#:8'0!zF&?!#3J%>!z[/@!#3J+>!zu1@!#3J+!s@5!#3J&!s@4!#3J'!s@5!#3J&!s@5!#3J&!s@5!#3J&!s@5!#3J&!s@5!#3J&!s@5!#3J&!s@5!#3J&!s@5!#3J&!s@5!#3J&!s@5!#3J<@!#3J<@!#3J>@!#3J4@!#3J1@!#3J;B!#3J`!tS+A!yB,?!tm1A!yB,!s@5!yB'!s@4!yB+!s@5!yB'!s@5!yB'!s@5!yB'!s@5!yB'!s@5!yB'!s@5!yB'!s@5!yB'!s@5!yB'!s@5!yB'!s@5!yB=A!yB=A!yB?A!yB5A!yB2A!yB<C!yB^!#9dCDQ2mfC!#9d7C!#9d<@!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9d;A!#9dAF!#9deC!#33+A!z^1D!#33+B!s@4!#33&!s@4!#33'!s@5!#33&!s@5!#33&!s@5!#33&!s@5!#33&!s@5!#33&!s@5!#33&!s@5!#33&!s@5!#33&!s@5!#33&!s@5!#33<D!#33<D!#33>D!#334D!#331D!#33;F!#33^!tQ+E!x~,C!tk1E!x~,!s@4!x~+!s@5!x~'!s@5!x~'!s@5!x~'!s@5!x~'!s@5!x~'!s@5!x~'!s@5!x~'!s@5!x~'!s@5!x~'!s@5!x~=E!x~=E!x~?E!x~5E!x~2E!x~<G!x~\!#91CHQ2mfG!#917G!#91<D!#91;E!#91;E!#91;E!#91;E!#91;E!#91;E!#91;E!#91;E!#91;E!#91;E!#91;E!#91;E!#91;E!#91AJ!#91eG!~o,E!z\1H!~o,F!s@3!~o+!s@5!~o'!s@5!~o'!s@5!~o'!s@5!~o'!s@5!~o'!s@5!~o'!s@5!~o'!s@5!~o'!s@5!~o'!s@5!~o=H!~o=H!~o?H!~o5H!~o2H!~o<J!~o]!tO+I!xb,G!ti1I!xb,!s@5!xb'!s@5!xb'!s@5!xb'!s@5!xb'!s@5!xb'!s@5!xb'!s@5!xb'!s@5!xb'!s@5!xb'!s@5!xb=I!xb=I!xb?I!xb5I!xb2I!xb<K!xbZ!#8QCLQ2mfK!#8Q7K!#8Q<H!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8Q;I!#8QAN!#8QeK!~S,I!zZ1L!~S,J!s@4!~S'!s@5!~S'!s@5!~S'!s@5!~S'!s@5!~S'!s@5!~S'!s@5!~S'!s@5!~S'!s@5!~S'!s@5!~S=L!~S=L!~S?L!~S5L!~S2L!~S<N!~S[!tM+M!xF,K!tg1M!xF,!s@5!xF'!s@5!xF'!s@5!xF'!s@5!xF'!s@5!xF'!s@5!xF'!s@5!xF'!s@5!xF'!s@5!xF=M!xF=M!xF?M!xF5M!xF2M!xF<O!xFX!#7qCPQ2mfO!#7q7O!#7q<L!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7q;M!#7qAR!#7qeO!~7,M!zX1P!~7,N!s@4!~7'!s@5!~7'!s@5!~7'!s@5!~7'!s@5!~7'!s@5!~7'!s@5!~7'!s@5!~7'!s@5!~7=P!~7=P!~7?P!~75P!~72P!~7<R!~7Y!tK+Q!x&,O!te1Q!x&,!s@5!x&'!s@5!x&'!s@5!x&'!s@5!x&'!s@5!x&'!s@5!x&'!s@5!x&'!s@5!x&=Q!x&=Q!x&?Q!x&5Q!x&2Q!x&<S!x&V!#79CTQ2mfS!#797S!#79<P!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79;Q!#79AV!#79eS!}s,Q!zV1T!}s,R!s@4!}s'!s@5!}s'!s@5!}s'!s@5!}s'!s@5!}s'!s@5!}s'!s@5!}s'!s@5!}s=T!}s=T!}s?T!}s5T!}s2T!}s<V!}sW!tI+U!wf,S!tc1U!wf,!s@5!wf'!s@5!wf'!s@5!wf'!s@5!wf'!s@5!wf'!s@5!wf'!s@5!wf=U!wf=U!wf?U!wf5U!wf2U!wf<W!wfT!#6YCXQ2mfW!#6Y7W!#6Y<T!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6Y;U!#6YAZ!#6YeW!}W,U!zT1X!}W,V!s@4!}W'!s@5!}W'!s@5!}W'!s@5!}W'!s@5!}W'!s@5!}W'!s@5!}W=X!}W=X!}W?X!}W5X!}W2X!}W<Z!}WU!tG+Y!wJ,W!ta1Y!wJ,!s@5!wJ'!s@5!wJ'!s@5!wJ'!s@5!wJ'!s@5!wJ'!s@5!wJ=Y!wJ=Y!wJ?Y!wJ5Y!wJ2Y!wJ<[!wJR!#5yC\Q2mf[!#5y7[!#5y<X!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5y;Y!#5yA^!#5ye[!};,Y!zR1\!};,Z!s@4!};'!s@5!};'!s@5!};'!s@5!};'!s@5!};'!s@5!};=\!};=\!};?\!};5\!};2\!};<^!};S!tE+]!w-,[!t_1]!w-,!s@5!w-'!s@5!w-'!s@5!w-'!s@5!w-'!s@5!w-=]!w-=]!w-?]!w-5]!w-2]!w-<_!w-P!#5AC`Q2mf_!#5A7_!#5A<\!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5A;]!#5AAb!#5Ae_!|w,]!zP1`!|w,^!s@4!|w'!s@5!|w'!s@5!|w'!s@5!|w'!s@5!|w=`!|w=`!|w?`!|w5`!|w2`!|w<b!|wQ!tC+a!vj,_!t]1a!vj,!s@5!vj'!s@5!vj'!s@5!vj'!s@5!vj=a!vj=a!vj?a!vj5a!vj2a!vj<c!vjN!#4aCdQ2mfc!#4a7c!#4a<`!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4a;a!#4aAf!#4aec!|[,a!zN1d!|[,b!s@4!|['!s@5!|['!s@5!|['!s@5!|[=d!|[=d!|[?d!|[5d!|[2d!|[<f!|[O!tA+e!vN,c!t[1e!vN,!s@5!vN'!s@5!vN'!s@5!vN=e!vN=e!vN?e!vN5e!vN2e!vN<g!vNL!#4%ChQ2mfg!#4%7g!#4%<d!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%;e!#4%Aj!#4%eg!|?,e!zL1h!|?,f!s@4!|?'!s@5!|?'!s@5!|?=h!|?=h!|??h!|?5h!|?2h!|?<j!|?M!t?+i!v2,g!tY1i!v2,!s@5!v2'!s@5!v2=i!v2=i!v2?i!v25i!v22i!v2<k!v2J!#3IClQ2mfk!#3I7k!#3I<h!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3I;i!#3IAn!#3Iek!{{,i!zJ1l!{{,j!s@4!{{'!s@5!{{=l!{{=l!{{?l!{{5l!{{2l!{{<n!{{K!t=+m!un,k!tW1m!un,!s@5!un=m!un=m!un?m!un5m!un2m!un<o!unH!~iDpQ2mfo!~i8o!~i=l!~i<m!~i<m!~i<m!~i<m!~i<m!~i<m!~i<m!~i<m!~i<m!~i<m!~i<m!~i<m!~i<m!~iBr!~ifo!{_,m!zH1p!{_,n!s@4!{_=p!{_=p!{_?p!{_5p!{_2p!{_<r!{_I!t;+q!uR,o!tU1q!uR?q!uR=q!uR?q!uR5q!uR2q!uR<s!uRF!~1DtQ2mfs!~18s!~1=p!~1<q!~1<q!~1<q!~1<q!~1<q!~1<q!~1<q!~1<q!~1<q!~1<q!~1<q!~1<q!~1<q!~1Bv!~1fs!{C,q!zF1t!{C?t!{C=t!{C?t!{C5t!{C2t!{C<v!{CG!t9+u!u6?u!u6=u!u6?u!u65u!u62u!u6<w!u6D!}QDxQ2mfw!}Q8w!}Q=t!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}Q<u!}QBz!}Qfw!{#?x!{#=x!{#?x!{#5x!{#2x!{#<z!{#E!t7+y!to=y!to?y!to5y!to2y!to<{!toB!|nD|Q2mf{!|n8{!|n=x!|n<y!|n<y!|n<y!|n<y!|n<y!|n<y!|n<y!|n<y!|n<y!|n<y!|n<y!|n<y!|n<y!|nB~!|nf{!z`=|!z`?|!z`5|!z`2|!z`<~!z`C!t5+}!tR?}!tR5}!tR2}!tR;p+01@!tU@!|5Cp+01AQ2m!sp$!|;7!s?,!|>8|!|><}!|><}!|><}!|><}!|><}!|><}!|><}!|><}!|><}!|><}!|><}!|><}!|><}!|>Ap+01C!|Ae!xE&!zU<!y-&!zX2!s<%!z[0!s9$!z^?!%Kz@!t?0B!t?8B!t?5B!t??D!t?>!{uGE!{u&D!{u;D!{u<!v'$!{x;!u/$!{{;!sC9!{~&!sC9!|%&!sC9!|+&!sC8!|/'!sC9!|2&!sC9!|5&!sC9!|8&!sC9!|;&!sC9!|>&!sC9!|A&!sC9!|D&!sC2!|G;G!|GiD!zf8E!zf5E!zf?!%Bn>!si,F!s|5F!s|?H!s|<!{bGI!{b&H!{b;H!{b@E!{b?F!{b?F!{b?F!{b?F!{b?F!{b?F!{b?F!{b?F!{b?F!{b?F!{b?F!{b?F!{b?F!{bEK!{b`!z8%H!zK5I!zK?!%9d<!sg,J!sg?L!sg:!{2GM!{2&L!{2;L!{2@I!{2?J!{2?J!{2?J!{2?J!{2?J!{2?J!{2?J!{2?J!{2?J!{2?J!{2?J!{2?J!{2?J!{2EO!{2fL!z6?!%0h:!u$$ZQ1[Q1\!xy&LO1O2Q1]!s5,Q!&MQ+;O1S3MO2S3NO!#@|&!se+{!se1!s5'Q!sR6!yR%!sR+!s5+!sR83!sR13!sR?6!sR16!sR?:!sR1:!sR?>!sR1>!sR?A!sR1A!sR?G!sR1G!sR?J!sR1J!sR?M!sR1M!sR?Q!sR1Q!sR6!sO%W!sO1W!sO1!s$9!#50FQ!#50%P!#50:P!#50?M!#50>N!#50>N!#50>N!#50>N!#50>N!#50>N!#50>N!#50>N!#50>N!#50>N!#50>N!#50>N!#50>N!#50DS!#50\p+01IQ1!#4L0N!#4L0N!{99!xL%O!#490O!#49>O!#490O!#49>O!#490O!#49>O!#490O!#49>O!#490O!#49>O!#490O!#49>O!#490O!#49>O!#490O!#49>O!#490O!#49>O!#490O!#49>O!#490O!#49;O!#490O!#49B1!y94P!y91P!y9?P!y91P!y9?P!y91P!y9?P!y91P!y9?P!y91P!y9?P!y91P!y9?P!y91P!y9?P!y91P!y9?P!y91P!y9?P!y91P!y9?P!y91P!y9<P!y91P!y9@!#:JFU!#:J%T!#:J:T!#:J?Q!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:J>R!#:JDW!#YD`!#3`0R!#3`0R!#3`>S!#3`0S!#3`>S!#3`0S!#3`>S!#3`0S!#3`>S!#3`0S!#3`>S!#3`0S!#3`>S!#3`0S!#3`>S!#3`0S!#3`>S!#3`0S!#3`>S!#3`0S!#3`>S!#3`0S!#3`;S!#3`0S!#3`@1!xc4T!xc1T!xc?T!xc1T!xc?T!xc1T!xc?T!xc1T!xc?T!xc1T!xc?T!xc1T!xc?T!xc1T!xc?T!xc1T!xc?T!xc1T!xc?T!xc1T!xc<T!xc1T!xc>!#9CFY!#9C%X!#9C:X!#9C?U!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9C>V!#9CD[!#9Ch!wX,!#32,V!#32>W!#320W!#32>W!#320W!#32>W!#320W!#32>W!#320W!#32>W!#320W!#32>W!#320W!#32>W!#320W!#32>W!#320W!#32>W!#320W!#32;W!#320W!#32>1!x54X!x51X!x5?X!x51X!x5?X!x51X!x5?X!x51X!x5?X!x51X!x5?X!x51X!x5?X!x51X!x5?X!x51X!x5?X!x51X!x5<X!x51X!x5<!#8?F]!#8?%\!#8?:\!#8??Y!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?>Z!#8?D_!#8?i!w;+!~\-Z!~\?[!~\1[!~\?[!~\1[!~\?[!~\1[!~\?[!~\1[!~\?[!~\1[!~\?[!~\1[!~\?[!~\1[!~\?[!~\1[!~\<[!~\1[!~\=1!w_4\!w_1\!w_?\!w_1\!w_?\!w_1\!w_?\!w_1\!w_?\!w_1\!w_?\!w_1\!w_?\!w_1\!w_?\!w_1\!w_<\!w_1\!w_:!#7;Fa!#7;%`!#7;:`!#7;?]!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;>^!#7;Dc!#7;i!vv+!~--^!~-?_!~-1_!~-?_!~-1_!~-?_!~-1_!~-?_!~-1_!~-?_!~-1_!~-?_!~-1_!~-?_!~-1_!~-<_!~-1_!~-;!w15`!w11`!w1?`!w11`!w1?`!w11`!w1?`!w11`!w1?`!w11`!w1?`!w11`!w1?`!w11`!w1<`!w11`!w18!#67Fe!#67%d!#67:d!#67?a!#67>b!#67>b!#67>b!#67>b!#67>b!#67>b!#67>b!#67>b!#67>b!#67>b!#67>b!#67>b!#67>b!#67Dg!#67i!vY+!}X-b!}X?c!}X1c!}X?c!}X1c!}X?c!}X1c!}X?c!}X1c!}X?c!}X1c!}X?c!}X1c!}X<c!}X1c!}X9!v[5d!v[1d!v[?d!v[1d!v[?d!v[1d!v[?d!v[1d!v[?d!v[1d!v[?d!v[1d!v[<d!v[1d!v[6!#53Fi!#53%h!#53:h!#53?e!#53>f!#53>f!#53>f!#53>f!#53>f!#53>f!#53>f!#53>f!#53>f!#53>f!#53>f!#53>f!#53>f!#53Dk!#53i!v<+!}&-f!}&?g!}&1g!}&?g!}&1g!}&?g!}&1g!}&?g!}&1g!}&?g!}&1g!}&<g!}&1g!}&7!v,5h!v,1h!v,?h!v,1h!v,?h!v,1h!v,?h!v,1h!v,?h!v,1h!v,<h!v,1h!v,4!#4/Fm!#4/%l!#4/:l!#4/?i!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/>j!#4/Do!#4/i!uw+!|T-j!|T?k!|T1k!|T?k!|T1k!|T?k!|T1k!|T?k!|T1k!|T<k!|T1k!|T5!uW5l!uW1l!uW?l!uW1l!uW?l!uW1l!uW?l!uW1l!uW<l!uW1l!uW2!#3'E21!#3'$20!#3'9!s?&!#3':m!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'>n!#3'C23!#3'i!uZ+!{~-n!{~?o!{~1o!{~?o!{~1o!{~?o!{~1o!{~<o!{~1o!{~3!u%420!u%020!u%>!sR-M!sR?Q!sR1Q!sR6!u%,!sO-W!sO1O!~#J5!~#&4!~#;4!~#?21!~#>22!~#>!sC6!~#,!sC6!~#,!sC6!~#,!sC5!~#-!sC6!~#,!sC6!~#,!sC6!~#,!sC6!~#,!sC6!~#,!sC6!~#,!sC6!~#,!sC/!~#;7!~#j!u=+!{P-2!{P?3!{P13!{P?3!{P13!{P<3!{P13!{P1!tS54!tS14!tS?4!tS14!tS<4!tS1!sO,!|{I9!|{&8!|{;8!|{@5!|{?6!|{?6!|{?6!|{?6!|{?6!|{?6!|{?6!|{?6!|{?6!|{?6!|{?6!|{?6!|{?6!|{E;!|{j!tx+!zz-6!zz?7!zz17!zz<7!zz17!zz/!s}58!s}18!s}<8!s}1!sO-!{wF=!{w&<!{w;<!{w@9!{w?:!{w?:!{w?:!{w?:!{w?:!{w?:!{w?:!{w?:!{w?:!{w?:!{w?:!{w?:!{w?:!{wE?!{wj!t[+!zL-:!zL<;!zL1;!sO+g00iCS3OQ1B!y6&<O1!s3$!%2l%2?!'YB$f0O5i231z!t\$!#V]$Q1Fp!{B$6!sU,>!'Yq&FO5Q!s~/=!s~&!tg&f0O2S3PQ1]f0!tZ&S3Q!t'%f^!t$&9O6!u@,1FO2S3RQ1]Q1F!u5-_S3S!t$$FQ1B!|lGC!|l&B!|l;B!|l@?!|l8f!|d>@!|d?@!|d?@!|d?@!|d?@!|d?@!|d?@!|d?@!|d?@!|d?@!|d?@!|d?@!|dEE!$tF]!z1$g00j=!yA%!+T531!+T9$!y5%,2HAO8!tw$[g00kYQ!+Qr%g00m3O!}2$[!+Bo%!+Pq,35O1S3TO1S3UO2S3VO2S3W!{#$nU!tFS!~6$!%FT'2S3X!~9$!s8'Q1cO2S3YO2S3Zg0103!t/Mg011P!s7$O1!}u'h!|i$\O2!s4$CQ1=g012VS3[Q1<g013<S3\f0!+EW&3O1O1S3]!w'$!sp$3!~5&0Q1Fg013ZQ1FO1O6!x4'[Q1<Q3\!~5$]O2S3^!s`+Q3SQ1=!s3$Q1=!sW&1OQ3^O1S3_f0O3i241b!t0$4f!{g$1FO1S3`g014;S3a!uD&O6i252HrpB2125!s+%!tO'_Q3`O3g015GS3bg0168S3cp,1p!%/U/!+Uw'3dO2S3eO2S3f!wV&!sU'!xn$!s7$!sE$g!s4%g017DS3h!sM+!sE$O2!zo+000S3iQ!tK$7aS3j!sM-S3k!sz'j!t3+!t$'Q3hQ!sT0!s{3lg018oS3mQ1PQ!u/%nQ1]Q1\Q1PO2S3o!so'd!#8q$!u2&!sf'p!s/'q!#7-&!s\$rg019WS3sg01:3S3t!t,%f1!x\$000i262Ha!w^$6S3uQ3rQ3sQ3g!}Z-6S3vQ!tg%!v}&aO1S3wO1S3xO2S3yQ!tl,x!tl+!wW%!sH%z!tw,{!s/'|!t:'!tb%x!tb,!t\'}!sH&!t%&z!vR-!sF$~!td&!}b$40!tT-U!vB,V!tI+4!%6C%S42!tI1U!tI443!tI1V!tI244Q3bp,1S!xh%45!sO%p,1S!xc1!sJ+!x^246Q3bQ1QQ1!+\V;!s+'3!#MO$!s$12!%\T'2S47!tT&8!tE&47!z82!sH&!tR39!xD'bO2S4:!v^,1b!x4,c!v^,;!s/'<!v^01b!v^5=!v^0!sk,!v^'>!x%'MO2S4?!x%-M!x%,N!tI,@!s/'A!x%1M!tI5B!x%1N!tI3C!w@+!}H+g01:WS4DQ1Bg01;o!#7Z'!w-1E!w-&F!w-'E!w-3E!w-8G!t@-c!t@+=OS4HQ1PQ!tF'=l!tF-!tH1I!tH&J!tH'I!tH3I!tH8Kf3g01?JS4Lg01?dg01@JQ!~|&O2Q3oeS4MO1S4NQ4@f6Q!s3%OQ4;f;!s3&PQ41f>!s3&QQ3{fA!s3&RQ3pQ1BQ3Gg01@kS4S!uO$AWS4TQ!s3&B7S4UQ1Bf!u>$Vg01BUS4WQ1B!sE$C3S4Xg01CWS4Y!s;'DBS4Zg01DaS4[Q4[g01EAS4\g01EaS4]!vM%FLS4^!s1&o!s-%GRS4_Q1BQ13O2S4`g01H5S4a!s9$WO2S4bO3S4cQ!s9&!}'-2{!|j'S4dO2O3S4eg01HXS4fQ!t6$Q4`!s^'sO2O3O4g01I?S4gO7g01I_Q!u8&Q4\O2S4hg01JAf0f2Q4LQ3Cg01K3S4iO2S4jQ1C!s9&Sf0f2O2Q4iO3dg01L?!t1$\f1O3O4S4ki274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!{u$:!#>J&!#>^$Qf0!u~&lQ4dO2S4mQ1hf0!uH&!|0$:f0!+O;%i2;7__arith!t%$;i2<7__sat41!s7$<i2=!s7%39!s7$=i2>!s7&7!s7$>i2?!s7&3!s7$?i2@!s7&!sj%@i2A!s7%28!s7$Ai2B!s7&!s{%Bi2C!sY&0!s7$C!s_'D!s=&2!s7$D!t/'E!s=&4!s7$Ei2F!s7&!#?5$Fi2G!s7&6!s7$G!ty'H!s=&!tW%H!uI'I!uk&!tL%I!s+$<i2J!s=&!tL%Ji2K!s7&!u`%K!w>-X!w4&nQ1t!#Ac%BQ1tQ!#O#-Ef0!#NO&!#Bf%5Q4nf0!#Nt-DQ4n!#Nt+fQ3iQ3kQ3lQ3nQ3qQ3uQ3vQ3yQ3|Q3}Q3~Q40Q42Q43Q44Q45Q46Q48Q49Q4:Q4<Q4=Q4>Q4?Q4AQ4BQ4CQ4FQ4GQ4JQ4KQ!~q$Q!~j$Q!~c$Q!~\$Q!~U-!~C$Q!~K&Q4VQ!~7&Q4X!{s,ZQ!}{$Q4\Q!}q$!|\'!}<12D!}2%o!}2%pQ!},6y!},%Q4gO7Q4hQ4k!w0$!z%%!w{%9!{]64lQ4oO2S4q!{S&y!{S6!sd$;!xJ%!xg%!y+%!s+$?!s+$@!s+$A!s+$B!s+$C!s>-D!sP-E!s+$F!s+$G!sn-H!t$-!y^&!s+$J!s+$!yH2!u%$rQ1z!yH,z!yH0G!yH&{!yU$O1!yO'p+01nQ4r!yR1FQ4r!sU,DO1!yY~!yY~!yY;2aO1S4s!yT%t!yT7}!yT]sO2S4u!yT&}!yT~!yTm!u%$vQ1~!yT,~!yT0I!yT%!#X+$G!yT1lQ4v!yT1HQ4v!sU,F!yT~!yT~!yT>]O1S4w!yT%x!yT621!yT]wO2S4y!yT%21!yT~!yTm!u%$zQ22!yT+22!yT0K!yT&3!ya$!yT1jQ4z!yT1JQ4z!sU,H!yT~!yT~!yT>[O1S4{!yT%|!yT74!yT]{O2S4}!yT&4!yT~!yTm!u%$~Q25!yT,5!yT0M!yT&6!ya$!yT1hQ4~!yT1LQ4~!sU,J!yT~!yT~!yT>XO1S50!yT$51!yT78!yT\50O2S52!yT&8!yT~!yTl!u%%3Q29!yT,9!yT0O!yT&:!ya$!yT1fQ53!yT1NQ53!sU,L!yT~!yT~!yT>TO1S5!~v$S55!yT7<!yT]4O2S56!yT&<!yT~!yTm!u%$7Q2=!yT,=!yT0Q!yT&>!ya$!yT1dQ57!yT1PQ57!sU,N!yT~!yT~!yT>NO1S5!~v$S59!yT7?!yT]8O2S5:!yT&?!yT~!yTm!u%$;Q2@!yT,@!yT0S!yT&A!ya$!yT1bQ5;!yT1RQ5;!sU,P!yT~!yT~!yT=1kO1S5!~v$S5=!yT7E!yT]<O2S5>!yT&E!yT~!yTm!u%$?Q2F!yT,F!yT0U!yT&G!ya$!yT1`Q5?!yT1TQ5?!sU,R!yT~!yT~!yT>UO1S5@!yT%A!yT7H!yT]@O2S5B!yT&H!yT~!yTm!u%$CQ2I!yT,I!yT0W!yT&J!ya$!yT1^Q5C!yT1VQ5C!sU,T!#:X~!#:X~!#:X;DO1S5D!yT%E!yT7K!yT]DO2S5F!yT&K!yT~!yTm!u%$GQ2L!yT,L!yT0Y!yT&M!ya$!yT1\Q5G!yT1XQ5G!sU,V!yT~!yT~!yT:3M!yL%H!yL7O!yL\3MO2S5I!yL&O!yL~!yLl!u%%JQ2P!yL,P!yL0[!yL&Q!yY$!yL1ZQ5J!yL1ZQ5J!sU,X!#3z~!#3z~!#3z;;O1S5!~n$S5L!yT7U!#3z\KO2S5M!yT&U!#3z~!#3zk!u%$NQ2V!yT,V!yT0]!yT&W!ya$!yT1XQ5N!yT1\Q5N!sU,Z!#@~~!#@~~!#@~;:O1S5!~v$S5P!yT7^!yT]OO2S5Q!yT&^!yT~!yTm!u%$RQ2_!yT,_!yT0_!yT&!&`g+!yT,NQ5R!yT1^Q5R!sU2g01L^S5S!ys%!$B%,g01M@S5TQ1]!sB4Q1[!s5,!sD$!sV%dS5U!sS4O3Q!s<%]!si03CQ!t'+^!t'@^!$V$H!%C:%2!%C::2!%C:?2!%C:63`O3S5VQ!$L97!%C1>2!%C1>2!%C1>2!%C1>2!%C1>2!%C1>2!%C1>2!%C1>2!%C1>2!%C1>2!%C1>2!%C1D2!%C1^1!yq&_!{:2NAS5Wg01NbS5Xg01P0S5Y!|,&cg01Q<S5Zp+02dg01RFS5[Q1BQ3E!}+$\!s/2p+02`!sC;!s/c!$L3+!s?&XQ3GQ1BO!,Y'7O3S5\!s/%!sV'F!s/'!zm$a!so+!z`%!s6-3!s626!s62:!s62>!s62A!s62G!s62J!s62M!s62Q!s62W!s6+!uf?!s$%p,2F1g01RcS5]O4S5^O3S5_g01SmS5`g01U;S5a!,x-0!s%~!s%'xO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5!'$`$1S5!&|w$!s$2S5zO1S5{O1S5|Q5OQ1xQ5aQ!s<%}O4S5~Q3EQ!{{$VIS60Q4ig01WWS61!sO$yO1S62Q!sR$6!y{$5XQ5`Q5|Q4d!st&1mQ!t0$64O1S65O4S66!sP1o!sP,!sK%7O1S68O4S69!sP1s!sP-!sK$:O1S6;O4S6<!sP1w!sP-!sK$=O1S6>O4S6?!sP1{!sP-!sK$@O1S6AO4S6B!sP050!sP-!sK$CO1S6DO4S6E!sP14!sP-!sK$FO1S6GO4S6H!sP18!sP-!sK$IO1S6JO4S6K!sP1<!sP-!sK$LO1S6MO4S6N!sP1@!sP-!sK$OO1S6PO4S6Q!sP1D!sP-!sK$RO1S6SO4S6T!sP03M!sP-!sK$UO1S6VO4S6W!sz1K!sP-!sK$XO1S6YO4S6Z!yd+XIQ65O1S6[Q3GQ5XO1O3S6\O3S6]O3S6^O3S6_O3S6`O3S6aO3S6bO3S6cO3S6dO3S6eO3S6fO3S6gO3S6hO3S6iO3S6jg01YWS6k!#7i&!#@p2!s0,f4!#Ay&!$[d+!#DP&!sK,0O!$ZA%!#G};!#Gqt!#Gk``Q4fQ4`!#G:GS6l!uk+f0!uc%1!s>$mf0!#;p,!#G1-!#G'~!#G',S6ng01ZgS6o!wh/^Q1PQ4HQ2tg01[GS6p!#6Z$6qO2S6rO2S6sO2g01[gS6t!s`-6sg01\JS6uQ1ZQ!$aN26sO2S6v!$m5$!$ak3!tC,Q2tO2S6wO2S6xO2S6y!t;$]5S6zQ3XQ6v!s+$yg01]^S6{Q3XQ3XQ4Lp-0Q3XO2O3g01^DS6|!w?$BQ1]!wB$!wV$0!s4%!$Mo$^iQ1]f1f0O2S6}O1i2L1y!sM$L!sS%S6~!{>7Q4L!{%0O2Q6sQ6xg01_GS70!tF'!s%/^!tR0!s19^!sS&!-<D%1_mS71!t|+`PS72Q1^!u#%O4O2i2M1m!sc$Mi2N1n!s1$NQ1P!vk$!#_O$PO2Q6rQ6wQ!tf84H!tfE!sJ$!tf+Q!ta'Q72Q4H!t\,!tW%!tR&!x6$!vF'tO2S73Q6q!yj%a4g01aYS74!tV,6pQ6p!tN:74!so&6pf0O1!t8&!#ND$tQ73O<OBOBS75O<O6!#3Kk!$Zh$!zF$76!$Zh+6w!$Zh'6x!$Zh'77!s/'8!$Zh/6w!$Zh379!$Zh/!sk,!~v$6S7:!#4n277Q4OQ4@f9!$WH$7;Q4;Q4QQ41!#UhFg01b8S7<!#5$6g01b\S7=!#5D8!#5[?!#V?$\O2S7>g01c@S7?!#5k+S7@!#6CBg01cgS7Ag01dNS7B!s|-PO2S7CQ10Q1aO1!#V|'S7DO7Q2fQ4[O1Q!u+:!tGEQ7AQ!t=%7CQ1<O3S7E!t0&O7S7FO8!#X5EZQ!$y6&1cO2S7GO!${>+f1O2S7HQ1]f!${1&S7I!xT-:!#8I-fgO!$Ss$!#XV4F!#8#,!#XV~B212KO4O3O6O8Q2iQ4T!-5n$7JQ7J!#P\&?Q7JO1S7Kg01e1S7L!#>@%dQ1OQ1hg01f7S7MQ!#O4$eQ!#O/CaQ!#MW@b!#MW1b!#MW1b!#MW1b!#MW1b!#MW1b!#MW1b!#MW1b!#MW1b!#MW1b!#MW1b!#MW1b!#MWMQ5]O4S7NQ5|O2S7OQ5OO2O1Q1xO4g01gAQ7Jf0O2S7PO!-Ke$Bg01gcS7Qf0O1Q7MQ7NQ5!$Oe$2i2O2bs!z]$OO2eQ!#Sg+Q5^Q5~O4eS7RQ5WQ5XQ5_Q63Q6if0Q1]Q7MQ5^Q6!zb$S!s4&5}O2S7T!sp563O4e!sm-6Q6hQ!#D9,!$Zg&Q1FfN!$N`&!$#T$!#_K$F!#Cu~!#Cu=6lQ6mf0Q1F!#BH~!#BH:Q6oQ1FQ6sO2Q6t!s1%Q!#A]%!%,&&6sO2S7U!#AV%!s<+xO2S7VO2Q6zQ3RQ7U!s+$VQ6{Q3RQ3R!#A/&RO2O3Q!#A&<6~!w]%!#>V&F!#@C&Q!#;~q76Q78Q79Q!#:g<Q!#:`QQ!#:[8Q7F!#8[+!#7\CS7W!t4$QQ!#710S7X!y-$fi!#7,~!#7,X!#6}-7KQ!#6p2Q7OQ4d!#3='Q!#31+Q!#3+/65!#3+$!~~;66!~419Q6g!~40!$_I,aO1!s0,fL!~B'!sB,!~I+!#7i&!~P~!~PH{p+034!#My~!#My<!~W$!v:+!~^+!s8-!~e&!$yH%!s?'O2S7YQ!&kx&!sc+S7Z!~~%!sC4xO2S7[!#3,$7YQ7!sI$7[Q6{!s/$Y!#3,%7Y!#3,E!xV5!#3;&!tm,!#3B~!#3BR7WQ!}z%!xX$7O1p+01U!~+~!~+~o!~+F8!~+B9!~+1<Q6f!~+0!$cy,aO1!s0,fJ!#ZM&0!~+4!#B_'!~+~!~+G!tV$!~+~!~+D!v:,!~+'!s8/!~+0!s?+O2S7\Q1]!sc2S7]!~+&!sC3!~+$^!~+&\Q7]!s+$^!~+$\Q7\!~+'\!~+E!xV6!#TE&0!~+~!~+e!xX%!~+&Q!~+~!~+~s!~+F;!~+B<!~+1?Q6e!~+0!$hQ,!xT$!s0'fH!~+'3!~+53!~+~!~+O3!~+~!~+H3!~+43!~+;3!~+-_!}g$!sc0S7`!~+&!sC3!~+$a!~+&_Q7`!s+$a!~+$_Q7_!~+'_!~+F!xV5!~+'3!~+~!~+f3!~+-M!~+~!~+~w!~+F>!~+B?!~+1BQ6d!~+0!$m%,!xT$!s0'fF!~+'6!~+56!~+~!~+O6!~+~!~+H6!~+46!~+;6!~+-b!}g$!sc0S7c!~+&!sC3!~+$d!~+&bQ7c!s+$d!~+$bQ7b!~+'b!~+F!xV5!~+'6!~+~!~+f6!~+-I!~+~!~+~{!~+FA!~+BB!~+1EQ6c!~+/!$qY-!xT$!s0'fD!~+':!~+5:!~+~!~+O:!~+~!~+H:!~+4:!~+;:!~+-e!}g$!sc0S7f!~+&!sC3!~+$g!~+&eQ7f!s+$g!~+$eQ7e!~+'e!~+F!xV5!~+':!~+~!~+f:!~+-E!~+~!~+}50!~+FD!~+BE!~+1HQ6b!~+0!$v1,!xT$!s0'fB!~+'>!~+5>!~+~!~+O>!~+~!~+H>!~+4>!~+;>!~+-h!}g$!sc0S7i!~+&!sC3!~+$j!~+&hQ7i!s+$j!~+$hQ7h!~+'h!~+F!xV5!~+'>!~+~!~+f>!~+-A!~+~!~+~4!~+FG!~+BH!~+1KQ6a!~+0!$za,!xT$!s0'f@!~+'A!~+5A!~+~!~+OA!~+~!~+HA!~+4A!~+;A!~+-k!}g$!sc0S7l!~+&!sC3!~+$m!~+&kQ7l!s+$m!~+$kQ7k!~+'k!~+F!xV5!~+'A!~+~!~+fA!~+&f|!~%~!~%~8!~%FJ!~%BK!~%1NQ6`!~%0!%#6,!xQ$!s0'f>!~%'G!~%5G!~%~!~%OG!~%~!~%HG!~%4G!~%;G!~%-n!}d$!sc0S7o!~%&!sC3!~%$p!~%&nQ7o!s+$p!~%$nQ7n!~%'n!~%F!xV5!~%'G!~%~!~%fG!~%'x!~%~!~%~<!~%FM!~%BN!~%1QQ6_!~%0!%'c,!xQ$!s0'f<!~%'J!~%5J!~%~!~%OJ!~%~!~%HJ!~%4J!~%;J!~%-q!}d$!sc0S7r!~%&!sC3!~%$s!~%&qQ7r!s+$s!~%$qQ7q!~%'q!~%F!xV5!~%'J!~%~!~%fJ!~%'t!~%~!~%~@!~%FP!~%BQ!~%1TQ6^!~%0!%08,!xQ$!s0'f:!~%'M!~%5M!~%~!~%OM!~%~!~%HM!~%4M!~%;M!~%-t!}d$!sc0S7u!~%&!sC3!~%$v!~%&tQ7u!s+$v!~%$tQ7t!~%'t!~%F!xV5!~%'M!~%~!~%fM!~%'p!~%~!~%~D!~%FS!~%BT!~%1WQ6]!~%0!%4m,!xQ$!s0'f8!~%'Q!~%5Q!~%~!~%OQ!~%~!~%HQ!~%4Q!~%;Q!~%-w!}d$!sc0S7x!~%&!sC3!~%$y!~%&wQ7x!s+$y!~%$wQ7w!~%'w!~%F!xV5!~%'Q!~%~!~%fQ!~%'l!~%~!~%}3M!~%FV!~%BW!~%1ZQ6\!~%0!%9B,!xQ$!s0'f6!~%'W!~%5W!~%~!~%OW!~%~!~%HW!~%4W!~%;W!~%-z!}d$!sc0S7{!~%&!sC3!~%$|!~%&zQ7{!s+$|!~%$!s8$!~%&z!~%F!xV5!~%'W!~%~!~%fW!~%'k!#=+~!#=+|K!~%FY!~%BZ!~%1!$|z'fP!su$!&Ua$\!$_g&5O2S7}Q3]!tH%OQ7}O1O3!s|4[O4eg01h`S7~!t%%O2O6!s$=S80O6O6g01iAS81!sr/!%#?%~Q6jO3O4S82eQ82g01jNS83!sB$!tJ'dQ7NO3S84!s[&6[!s/'!%#\%Q!%$7'!%$j'!%%E'!%%x'!%&S'!%'-'!%'a'!%+<'!%+o'!%,J'!%,}'!%-X'!%/3+~!%$o,85!$eL>O3S86f0O4Q!u{+dQ7NQ86O4S87eQ87g01kbS88!we'Gp+02fQ3FO2S89Q1O!#6E%!%;g-!sK+@O2S8:Q1YO3S8;Q3sO2p+02^Q88Q!s6$p+02]Q1MO4!%@_-!s~$Q!$jT'f!$jTDb!$jTAc!$jT1c!$jT1c!$jT1c!$jT1c!$jT1c!$jT1c!$jT1c!$jT1c!$jT1c!$jT1c!$jT1c!$jTS8<Q62O2!wO18:!vg&8<Q5|!sD&3sO2O2S8=eQ8=eg01l=Q8<!w/%3Eg01mKS8>!$jz$mkS8?O2S8@g01o9S8AQ1BQ8?Q1LQ62O!{`$8@Q!s=,PQ5|O4Q3GQ8@!u2%S8BO3S8CeS8DQ8CQ8!&cz+!u`%2S8E!%@u%c!$s?$8F!$fp%!&wT$!$[P'XO2S8GQ1]Q1XQ3zO2S8HO2S8I!uJ$S8JO2!yp$EQ8F!#=c~!#=c2p-0Q!$f'X!$wU:g01oY!sB7f3O6S8K!$xA-@!$fdBi2P4__p!&ON$PS8L!t~&1ZQ3Pf1O2Q7H!$f|-!s+$PS8Mf0!w^%36!&Z6$+036p+030O!&L#$!#@:~!#@:4!x?~!x?~!x?$8KQ!$}=0D!wzC!wr'N!wr+f1Q!$|?$]f1!&^e2!wy+Of0!|i+36!wy~!wyHO4Q88Q3ZQ8J!s/$XQ3Y!#H3~!#H338LQ!{+$3Y!%#A/!z|~!z|~!z|LQ8NQ!xx$3X!um~!umH!xp%8IQ3s!s/$GQ8H!~#~!~#~!~#%!%1uF!09]7!s%>1!s%R!sh42]O1S8PO!%M;+8QO1!s$aS8RO2Q7?Q4c!%Bq&8KO7S8S!#4s'!v&@7>!sc0!#5EH!#:6+1[Q8RQ4lO!0/A$8T!#>A&Qf1!&bv$8U!#5X6f0Q3Wp,2spfh!~E~!~EJ!%i0,!~Q~!~Q$4RQ3{!#:Uu!%8EC?!%8E,0Q3T!%9Q,O7S8V!yEI4c!%9700Q3w!sp/!yUQf1Q1[f0Q3V!#Fh$WQ1]Q8U!&xf2!yJ,!z,%!#E6$X!yU%k!yU0!#TR-!y[~!y[%!s+$!#TR'!#M4%!#M6%!#G2%g020=S8Y!#M8%g!#M8Dc!#M8Ad!#M81d!#M81d!#M81d!#M81d!#M81d!#M81d!#M81d!#M81d!#M81d!#M81d!#M81d!#M8TZQ5yO2S8[O2!y#$[Q!0Zb'!#K'+8YQ8ZQ5zO2S8\!sO&\!sO>{O2S8]!sO&]!yy$O2!#Mz%O2S8^eQ8^eg021GQ8ZQ3EQ8>Q74Q1BO2S8_Q8A!s4%Q5yQ1c!#Mh%!s=/z!s=9{Q3z!#N#%_O1S8`!uf%S8aO2S8beS8cQ8bQ88Q!#6P'1\!v+%1nf0O2S8!'+M%8dQ1IQ8PO1S8e!u'%f!|$$!'?D$!sd4mQ1nO!%OG$8g!si&g!#;=/!#9u&S8hO1S8i!s{%j!s{%S8k!v=$Q1Bp,3HF0f0O1Q8feQ8fe!#`x%88Q!sL$!sJ'1!sJ%jeQ8j!sJ'!#V3,B!{~/2VS8l!{~&i!{~Ee!{~Bf!{~2f!{~2f!{~2f!{~2f!{~2f!{~2f!{~2f!{~2f!{~2f!{~2f!{~2f!{~Um!y$%3S8n!x=&nQ8!&~a&!xu5Q8lQ8m!xv-3S8o!s_&oQ!x\%!s_&!#Vi&peQ8peg023a!w`&h!w`Ed!w`Be!w`2e!w`2e!w`2e!w`2e!w`2e!w`2e!w`2e!w`2e!w`2e!w`2e!w`2e!w`SQ!~R21!w]$!s=5!wO%Q8iO4Q!~f&2S8qeS8rQ8qQ88g0250!#`n%hQ8mQ8Ag026>S8sQ3Cg027JQ!%jl%WO3S8tQ3JO4S8uO4S8v!#I2%!xj%5RO!':n$!-Ee&2S8wQ3NO2!#IM~!#IMk!#F=P5P!#?fV!#F'+hQ8U!%KJ$!#F%@j!#QH~!#QHl!wj/!x&/!wv2;!#op%!wvh!#DnJ!&0R'bO3S8xQ7?Q!%W#+!x+PW!{E&8U!{E$!'7}2!x+,!#DX&j!#S_~!#S_=!#dF+hQ7MQ8m!%RU$8y!z1&!u>'y!u>,O2eg028VS8z!~e$tO2eQ3Cp-0g029aQ!~n$Q8uO3g02:>!#39,g02;H!sF-S8{O4Q!sm&{O2n010!s#$20101eQ8veQ1MO4g02;e!#4%-!#A7$!so$O2S8|Q8uQ3GQ8|!#nm$}O4S8~eS90Q8~Q5W!sS$>Q8?!#Ag$91Q74O2S92Q92Q8>Q!s7$p-0f0!sM+p-0f1g02=4S9!'LW%Q8AQ1=Q74!#t|&!#mq&o!#9}Dk!#9}Al!#9}1l!#9}1l!#9}1l!#9}1l!#9}1l!#9}1l!#9}1l!#9}1l!#9}1l!#9}1l!#9}1l!#9}Rf1O2f0O2O1f!%j@%Q1si2R1kn200112L00012112Q12Ri2S1a!s?&S!s?'L12N!|t$SS94Q8A!w}%Q8A!wx%!#9s$O4Q1xO4S95Q3E!xM$!sN74d!sN+6!sN@o!sN+7!sN@s!sN+8!sN@w!sN+9!sN@{!sN+:!sN?50!sN+;!sN@4!sN+<!sN@8!sN+=!sN@<!sN+>!sN@@!sN+?!sN@D!sN+@!sN?3M!sN+A!sv@K!sN+BQ3GQ92O1S9CO3S9DO3S9EO3S9FO3S9GO3S9HO3S9IO3S9JO3S9KO3S9LO3S9MO3S9NO3S9OO3S9Pg02>?S9Q!~o&1XQ1W!%|T%6qp,3HR!%Ze&6qO2S9R!#f0~!#f03!#;`1g02?PS9S!#;5%!%|/G!#b['!'xO$7?!&DZ&tO2S9T!%|GAQ1[!sc'!sX$f!'?i$!#:r~!#:r3S9U!w;~!w;5!#?xA!#g$Vc!#De/!#@BF5PQ9TO3Q7?Q8x!#^w'!%p;G1[Q4lQ5Q!#>%'5Q!x&$Q!&I`$1WO2S9V!#NM'!&IX7!#@=~!#@=-:Q!#<zCj!#<zDf!#<zAg!#<z1g!#<z1g!#<z1g!#<z1g!#<z1g!#<z1g!#<z1g!#<z1g!#<z1g!#<z1g!#<z1g!#<zRS9W!#Cl$9X!%oC-O2S9YeQ!s&'5WQ92Q94Q96Q9OQ!#5K1!%mf$!#5K'9RQ!}-~!}-~!}-44e!}-N4e!}-b4m!}-+4m!}-%!|{~!|{j9X!%iS-O2S9ZeQ!s&'!yM,7Q9N!yM4r!yM~!yM~!yMEp!yMOp!yMcq!yM,q!yM~!yMto!yM0[eQ!s&'!yM,8Q9M!yM4v!yM~!yM~!yMEt!yMOt!yMcu!yM,u!yM~!yMts!yM0\eQ!s&'!yM,9Q9L!yM4z!yM~!yM~!yMEx!yMOx!yMcy!yM,y!yM~!yMtw!yM0]eQ!s&'!yM,:Q9K!yM4~!yM~!yM~!yME|!yMO|!yMc}!yM,}!yM~!yMt{!yM0^eQ!s&'!yM,;Q9J!yM3!%VS$!yM~!yM~!yM@51!#QAN1!#QAb!#hD+52!yM~!yMs!%RH,O2S9_eQ!s&'!yM,<Q9I!yM47!yM~!yM~!yME5!yMO5!yMc6!yM,6!yM~!yMt4!yM0`eQ!s&'!yM,=Q9H!yM4;!yM~!yM~!yME9!yMO9!yMc:!yM,:!yM~!yMt8!yM0aeQ!s&'!yM,>Q9G!yM4?!yM~!yM~!yME=!yMO=!yMc>!yM,>!yM~!yMt<!yM0beQ!s&'!yM,?Q9F!yM4C!yM~!yM~!yMEA!yMOA!yMcB!yM,B!yM~!yMt@!yM0ceQ!s&'!yM,@Q9E!yM4G!yM~!yM~!yMEE!yMOE!yMcF!yM,F!yM~!yMtD!yM0deQ!s&'!yM,AQ9D!yM4J!yM~!yM~!yMEH!yMOH!yMcI!yM,I!yM~!yMs!%6m,O2S9eeQ!s&'!yM,BQ9C!yM4N!yM~!yM~!yMEL!yMOL!yMcM!yM,M!#3t~!#3trK!yM0feQ!s&'7~!yM%!%0^@g02?nS9!'FM&9WQ!$3$$95Q9PO3S9hO3S9ieS9jQ9iQ4LQ4T!$2x%kQ9hO2S9lQ1CQ9kg02A:S9mQ1gg02BGS9nQ5wQ4iQ3EQ3C!s/$GQ3CO1O3S9oQ3EQ1?Q8?O1g02CjQ5}!#}y%!s;+E5S9p!s9-Q!s4~!s4fG!s4'!$#y@S9qg02FBS9rQ2lQ8BQ8ag02GTS9sQ!$'K@g!$'K'O2Q8}O5S9tO7Q!wj%udQ9ug02H4S9vp,2fxQ1gQ!wK%9oQ9q!t9%Q8}p+02l!t6?h!t6+S9w!sF'!$+^0i!$+^1i!$+^1i!$+^1i!$+^1i!$+^1i!$+^1i!$+^1i!$+^1i!$+^1i!$+^1i!$+^1i!$+^FS9x!$+_&Q2lQ1HQ1<!s/$!2@|$<Q2lO2dO3S9yp+02kQ2ng02IES9zQ65Q3EQ8?Q5a!$Uk$!s4%!s='g02JTQ5|g02KbQ!-9x$S9{!sZ-pO1S9|!s7-qO1S9}!s7-uO1S9~!s7-vO1S:0!s7-wO1S:!tI+8!s/';!s/'2!sR,5dO1S:2!s@7f!u4+5aQ5g!s40h!s40i!s40j!ul,>!s/'A!s/'D!s/'G!s/'J!s/'M!s/'P!s/'S!s/'V!s/'Y!t6-u!tD0v!s40w!s40x!xd%!}K$3!s$GS:!sC@4Q3Gg02M0S:5O1Q1mQ6XO1S:6!tB$!$[`,6X!$z+T!s%~!s%&8hO!$yq@:7!sGA!s$ES:!2M9$:9!$^m46UQ!s=8R!s=9O!s=9L!s=9I!s=9F!s=9C!s=9@!s=9=!s=9:!s=97!s=94!s=85yQ1IQ:7O1S::!sE6zQ!s=8{!s\$8O1!$bs5n!t78!$c2&!sB8o!s=9p!s=9q!s=9u!s=9v!s=9w!s=9x!vD9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9!xV95!x:95!x:95!x:95r!s=9s!s=9t!s=9!y#95!y#95!y#95!y#&!$vd&!s$}S:!#;m$sQ8tQ3GQ8sO1O3S:<!s3$>!s?$sO2O1S:=!sF'!sW$>Q92Q8?O2S:>Q8A!s4%Q9BQ6Y!uF%!s=0AQ6V!s=6@Q6S!s=6?Q6P!s=6>Q6M!s=6=Q6J!s=6<Q6G!s=6;Q6D!s=6:Q6A!s=69Q6>!s=68Q6;!s=67Q68!s=66Q65!s=65Q5}O4Q3GQ:>!#GcA:?O9S:@Q86!#Kx%4LQ8>g02N<S:AQ4T!%SE$2S:BQ8AQ!s9,Q!s[$O4S:CO2Q1CQ:Bg02OKS:D!#GN+4i!#GQ%!#Hj,Q!#He$9w!#HB&:EQ!%TT&8Q:CO3dQ4jg02PRS:FQ16f0O1Q16f1O1Q1!%O6$6f2O1f1f0!%Yr'1Ef3f2O2!s/%1O2O3S:G!$id$!sI,2f1!sI%!$a=$!sc%6f3O1!sA$!'hh%S:HQ:G!sB&4O1!t$$!sB&g02Q0f2!tJ%f0n20!$gU&12!s-%0i2T2b!%[>$Ti2U2b!%K5$U!s+$NQ!uJ4:HpB112T!s+$U!s+$Nf0Q1<Q2mQ1OQ2lO1S:I!%`i&l!w5%!uG$!sK%!uI$Q1<Q:IO2O3dO4i2V1!#RY$VS:Jf6f5f4f3f2Q3SQ9kQ9h!s+$!#Q[&!$Qk$m!$QkDi!$QkAj!#JC+0!s623!s626!s62:!s62>!s62A!s62G!s62J!s62M!s62Q!s62W!s6+!$QkO:Kf0O3i2W1l!x=$WS:Lf1Q9m!{Z6:EO7f0O6ON!'uD-g02QTS:MQ:Kg02R_S:NQ:@O1S:O!{5%ZQ3BQ1CQ3CQ!2I7$2SiS:Pg02U7Q8Bg02VEO2S:QQ:!$p'$3JO3S:R!%X7%!'p{'!,qp%S:S!'p~-!tP%WNS:T!$o2%lQ:KQ:@O4!'w-:mQ!#N]$!,wk$S:U!'w1+Q!%YJ$!uA$XXS:V!uA&WO2O1g02Y`S:XQ:K!se$g02ZmS:Y!sJ&ZO3!'wf%O!'rH/!'xi/:!$YI&n!z\Ej!z\Bk!z\2k!z\2k!z\2k!z\2k!z\2k!z\2k!z\2k!z\2k!z\2k!z\2k!z\2k!z\U[Q!y\0!y'430!y''\!y'2Q!x~+mQ:[!x~@n!'}-%m!x~&]!x~5[Q!xq%Q:XQ:[!s|&!x_9Q!'~HEo!t@&n!'~H:n!'~H?!2mB$!v3$!'~::!0:%4!'~:,!sC5!'~:,!sC5!'~:,!sC4!'~:-!sC5!'~:,!sC5!'~:,!sC5!'~:,!sC5!'~:,!sC5!'~:,!sC5!'~:,!sC5!'~:,!sC-!'~:931!'~:\S:^f0!~o230!~oEl!~oBm!~o2m!~o2m!~o2m!~o2m!~o2m!~o2m!~o2m!~o2m!~o2m!~o2m!~o2m!~oU_!~oC2!~o'`!~o<oQ:_!~o?30!}U&!0Cq$S:a!~o5_!~o/_!s|&!~o3!xN01!xNEm!xNBn!xN2n!xN2n!xN2n!xN2n!xN2n!xN2n!xN2n!xN2n!xN2n!xN2n!xN2n!xNUbQ:Of1!xN51G!#G+$!xT&!#G8'c!xT;30Q:b!xT@!-'F%3!-',$S:d!xT+1!xT'b!xT/b!s|&!xT1!#8=E33!t8&2!#8=9!s?&!#8=:o!#8=C30!#8==!sC6!#8=+!sC6!#8=+!sC5!#8=,!sC6!#8=+!sC6!#8=+!sC6!#8=+!sC6!#8=+!sC6!#8=+!sC6!#8=+!sC6!#8=+!sC/!#8=:5!#8=^ef0!~g,3!~gEo!~gA30!~g1!s6/3!s626!s62:!s62>!s62A!s62G!s62J!s62M!s62Q!s62!v~'!~gSfQ:Of3!~g86!~g-6!~g'g!~g<3!w>&4!w>D30!w>B1!w>21!w>21!w>21!w>21!w>21!w>21!w>21!w>21!w>21!w>21!w>21!w>Uh!#62?4!#4x%!#5X$S:i!#4{'4!#62&h!#62-h!sS%!#622!xB57!xB-!-';%S:j!xB<4!xB&5!xBE1!xBB2!xB22!xB22!xB22!xB22!xB22!xB22!xB22!xB22!xB22!xB22!xB22!xBUk!xB@!-4m%3!-4T$S:l!xB+5!xB'k!xB/k!sS%!xB0!#;LF7!t6&6!#;L:6!#;L>33!#;LD4!#;L>4!#;L>4!#;L>4!#;L>4!#;L>4!#;L>4!#;L>4!#;L>4!#;L>4!#;L>4!#;L>4!#;LD9f1O2S:m!#;OZnf0!~X3!sy$Q:mO3S:o!~O<7!~O&8!~OE4!~OB5!~O25!~O25!~O25!~O25!~O25!~O25!~O25!~O25!~O25!~O25!~O25!~OUp!~O@8!}?&7!~O&q!}B+8!~O'p!~O/p!sS%!~O1!wc/8!wc&9!wcE5!wcB6!wc26!wc26!wc26!wc26!wc26!wc26!wc26!wc26!wc26!wc26!wc26!wcUr!wc@!-:~%3!-:e$S:s!wc+!&A0&:r!wc/r!sS%!wc-!#72F;!t4&:!#72::!#72?7!#72D8!#72>8!#72>8!#72>8!#72>8!#72>8!#72>8!#72>8!#72>8!#72>8!#72>8!#72>8!#72D=!#KX^tf0!}v,:!}v&;!}vE7!}vB8!}v28!}v28!}v28!}v28!}v28!}v28!}v28!}v28!}v28!}v28!}v28!}vUu!}v@<!|h&!3Co$S:v!|k+<Q!&L$,3<!w2E8!w2B9!w229!w229!w229!w229!w229!w229!w229!w229!w229!w229!w229!w2Uw!#5A-w!vv%!#5A/!wK9!-AJ%3!-A1$S:x!wK+=Q3`!s@,O4S:y!&\3'!ss/!sY0!w~/=!w~E9!w~B:!w~2:!w~2:!w~2:!w~2:!w~2:!w~2:!w~2:!w~2:!w~2:!w~2:!w~2:!w~Uz!+/k$!w~%z!w7%3GQ:5O1!x'D>!x'&=!x'&{!wP+>!x'&!s@%O4!#5Q$ef0O1S:|Q:yQ3OQ1=Q3`Q1=!t,;?!t,&>!t,&}!t,+?f0!s?,O4!y+$4!#;Z%Q!-2z,S:~!yB1!tp-!#</'!tr'S;0g02\6S;1!#=+C@!ti&?!#=+:?!#=+?<O1O1S;2!#=/@=!sL%3!#=2:!sF&4!#=5:!sF&5!#=8:!sF&6!#=;:!sF&7!#=>:!sF&8!#=A:!sF&9!#=D:!sF&:!#=G:!sF&;!#=J:!sF&<!#=M:!sF&=!#=P:!sF&>!#=S@!35>[S;?f?Q88!z@1!{'-!yC+!{-'S;@!tx,1Gf?Q2oO2S;A!yP,;!#?T$S;B!sP3rO2S;C!+xv$;D!sD3uO2S;E!yr,!z@&FO3S;G!sS3wO2S;H!z#,!sS&IO3S;J!sS3yO2S;K!z4,!sS&LO3S;M!sS3|O2S;N!zA,!sS&OO3S;P!sS3~O2S;Q!zN,!sS&RO3S;S!sS231O2S;T!z[,!sS&UO3S;V!sS33O2S;W!zh,!sS&XO3S;Y!sS36O2S;Z!zu,!sS&[O3S;\!sS38O2S;]!{&,!sS&^O3S;_!sS3:O2S;`!{7,!sS&aO3S;b!sS3<O2S;c!{D,!sS&dO3S;e!sS3>O2S;f!{Q,!sS&gO3S;h!sS3@O2S;i!3TL/;j!{s01GfA!#a,,A!{y5S;kO2S;lO2S;mO2S;nO2S;!z|$pO2S;qO2S;!za$sO2S;tO2S;!zR$vO2S;!z/$xO2S;!yd$zf0Q88Q;BQ;yg02\PS;{Q1=Q!{o%!#=w'?!#=wD;!#=wA<!#=w1<!#=w1<!#=w1<!#=w1<!#=w1<!#=w1<!#=w1<!#=w1<!#=w1<!#=w1<!#=w1<!#=wS;|g02\nS;}Q:4Q2oO2!$gL$O!v=$O1f;Q2oO1S;~Q4L!xZ$!s@'O2!-IB'!w?$!s='!-I4%!s8&<O1!s3$CQ1=!#|c$!#4W$!3Dm%!#=1$S<0g02^8S<!&}S$=Q1O!sf'Q3CQ1B!,0f$3<!+gb-S<2!s:2!&$o,000S<3!$?@%1=!zJ%Q1OO2S<4Q5S!st65!,1\'!s@1Q!,1\13<O2Q<2O3S<6!tf&=!sp17!,2Q-3>!sC18!sv4>O2S<9!vB$!zT$@!uj%f!sC$@!uU=:O3!,+k&3?!t31;!$r7~!$r73!'$v%p+03S!$o_~!$o_:!y\$V!$EP$!vz2?O2S<<!$u=~!$u=6!$u@4g02^UQ1BQ!-@M$!,1n$!%y3%O4S<=!&5|B!$u1@!,;q$!-T6%2S<!&Z8$!+vh'!&hb'!t&W`Q7AQ<>!sr3!s[C4f!s[,S<?O8!&o%DX4__x!#AU$X!ve&1[!+p7$!+sw$2!$J@&f2f3O3S<@!#9['!&7b0Xf0!xv1SfCfcO!-=Z$!zZ~!zZ?n2002124!}z&11000!s'$i2Y2b!%}b$Y!s+$4O!&|y'!#6C';2O3eQ1Gf@!#C|$<Af0O6i2Z1!u#%ZQ88Q;DQ;xQ!#;T%C!#;T%;|Q!#8+%r!#8+%3`f;Q2rO1S<!+tK$=Q3`O2S<CO6Q;D!#N;/!#=x+!#Dr$<D!'5c'!#Mi6!sV,@!sV$!-Zp=f0Q3`!sq'!sG7!s4$!t<,!tx%!sw%2Q3`!tE0!te$!-B_$ZS<E!v1-GQ;w!v1'E!v14u!v1&;Ff;Q2uO1S<!&,:$=Q;FO2S<GO6Q;G!#:r%;3!#:k1!#>e$>!#:k-!sd'3O2!u}&uO2f0O6S<H!te-JQ;v!te'H!te4w!te'If;Q2wO1S<I!t#'IO2S<JO6Q;J!te'4!te2!#@<$!te84!te+w!te'K!te-MQ;u!te'K!te4y!te'Lf;Q2yO1S<L!t#'LO2S<MO6Q;M!te'5!te33!te<5!te+y!te'N!te-PQ;t!te'N!te4|!te'Of;Q2|O1S<O!t#'OO2S<PO6Q;P!te'6!te36!te<6!te+|!te'Q!te-SQ;s!te'Q!te4~!te'Rf;Q2~O1S<R!t#'RO2S<SO6Q;S!te'7!te3:!te<7!te+~!te'T!te-VQ;r!te'T!te331!te'Uf;Q31O1S<U!t#'UO2S<VO6Q;V!te'8!te3>!te<8!te'31!te'W!te-YQ;q!te'W!te43!te'Xf;Q33O1S<X!t#'XO2S<YO6Q;Y!te'9!te3A!te<9!te+3!te'Z!te-\Q;p!te'Z!te46!te'[f;Q36O1S<[!t#'[O2S<\O6Q;\!te':!te3G!te<:!te+6!te']!te-_Q;o!te']!te48!te'^f;Q38O1S<^!t#'^O2S<_O6Q;_!te';!te3J!te<;!te+8!te'`!te-bQ;n!te'`!te4:!te'af;Q3:O1S<a!t#'aO2S<bO6Q;b!te'<!te3M!te<<!te+:!te'c!te-eQ;m!te'c!te4<!te'df;Q3<O1S<d!t#'dO2S<eO6Q;e!te'=!te3Q!te<=!te+<!te'f!te-hQ;l!te'f!te4>!te'gf;Q3>O1S<g!t#'gO2S<hO6Q;h!te'>!te3W!te<>!te+>!te'i!te-jQ;k!te'i!te4@!#Ok'Q8wO1S<jf;Q3@O1S<k!t/&<jO2S<l!#Oh+iQ<jO3S<m!t{&<j!t{1!#V:'!tv&!#OP0Q8w!sG$Q<4!%?8~!%?8Q!#F`?8x!,?sM!ub$CQ1BQ9V!#@_$!%>%~!%>%F8!y5&@!y5'n!s?$Z!#Zv$f9f1g02_3S<of1Q3!403O!4-Q,Q3IQ4jf0O5!#c|%!,`B$1!&uC$!s$?i2[3Hms!tc$[i2\4__r!~N%\!si$[i2]4Hinv!s4$!,?3%n211100001012!#S2%!sF$Vi2^9erunA_Hfr!s9$^!sYE_8!sY&!4/Z$_!sXC!s+$2!sL'0!sL-!$pP$i2`1e!u:$`i2a5Hacc!uW%ai2b4Hac!uW%bi2c4Hso!yd%ci2d3Hfb!s3$di2e3Hv!s3%ei2f5Hpin!sk%fi2g4Hsc!#Jg$gi2h3Hs!sx%hi2i2C!,B:$i!#S,62_O2!'N0+!,R}&Q60Q3JQ61Q!,Rk&<pQ6iO3S<qQ!,/<-!s=$f0Q1[Q7TQ7S!'O:4<pO4eQ!'Mh$Q!'Mc9<qO3O4S<reQ<rQ!'M^$!'MN~!'MNM<pQ!'M;C<s!'M;5<sO4S<teQ<tQ!'FY%!&wY$rQ8qQ!&^?$!%Fn$!%F[&!$q$2!%FQ$3JQ!%FQ+<uQ9qQ!%Bo+<vdQ<vQ!%Bj3!sN%!%Bj09wQ!%?a0!%?G+Q!%?BDQ!%?-'!%>~'!%>v'!%>n'!%>f'!%>^=5!s\'!%>V'5}Q!%;X?<w!#yn&Q:6Q:;Q:<Q!%&=,:?O9S<xQ<s!#pX%4LQ!$}o3!sF$O4S<y!#VF$:BQ!$}j1!vQ%!$}N/<y!$}N$Q!$ye8!$u|6!sl'!$u|6Q:MQ:KQ:NQ<xO1S<z!$ur7Q:PQ:QQ<!'#P%JO3S<{Q!$uG3Q!$uB0<x!#|{1!$u$7Q:V!tJ&|!#}p'!$tv$Q:Y!s@&}!$tqI:[Q!u80<{Q!$q7B!ts5!$pu7!tk-!$pu%!tc:Q!$jb0:_!t`5!$g$A!t`5!$ff7!t`-!$ff%!t`4!tR'bQ<z!$cC,<{Q!$b~B!tR5!$bd7!tR-!$bd%!tR2Q!$\Q&:fQ<z!$Y-,<{Q!$Xi?:h!tR6!$U+7!tR-!$U+%!tR3!t@,!$Tg>:k!t@6!$Q&7!t@-!$Q&%!t@0Q!$Jl&<{Q!$JX?:p!t@6!$Fs7!t@-!$Fs%!t@1!$Fs0:r!s~6!$C67!s~-!$C6%!s~-Q!$<{2:u!s~6!$9>4:w!s~/!$5s%!s~0|Q:yQ:~Q;0Q!$-<$!$#b&;@Q!#vM/Q!#vH1!#J3$<w!#rx-!#n$,1S<~Q!#ry'<~!#rr0<!-mD&=Q<~Q<0!#Ik2!sn+Q<3Q<4Q<5Q<6Q!#pL'<8Q!#o|&!sQ/!#o\$!#oH~!#oH5!#lB7Q!#k|a<>Q7A!#klm?!#kl5!#k?F!s+$!#k7&6}!#k:$2O2Q!#j}>p+03S!w^,!#j}~!#j}HQ<<Q6n!s6,!#k5;!s_$!#k/2<~!#k$%!#jv$!sD$!#jqB<w!#jq-Q<BQ!#j_&!#hOI<w!#hO-Q<FQ!#h=&!#gQI<w!#gQ-Q<IQ!#g?&!#fSI<w!#fS-Q<LQ!#fA&!#eUI<w!#eU-Q<OQ!#eC&!#dWI<w!#dW-Q<RQ!#dE&!#cYI<w!#cY-Q<UQ!#cG&!#b[I<w!#b[-Q<XQ!#bI&!#a]I<w!#a]-Q<[Q!#aK&!#`_I<w!#`_-Q<^Q!#`M&!#_aI<w!#_a-Q<aQ!#_O&!#^cI<w!#^c-Q<dQ!#^Q&!#]eI<w!#]e-Q<gQ!#]S&!#\gI<w!#\g+<jQ<kQ<lO6Q<mQ!#WA4Q!#W<$I!#V]\!sx$[!s+$!#VN%!s+$]!#U9G^!sLH!#V,c!tl$!xn%a!s+$!#UM$!x?%d!s+$!#VL$!wh%g!s+$h!s|$i!#5W21!#5W:i2j3Cl!#8i$j!s+$Vi2k3C!#8v%k!s9'l3C2!#5l$l!s9'm3C!/Rq%m!s9'n3C2!vz%n!s9'o3C2!'5R$o!s9'p3C2!+$k$p!s9'q3C2!#^E$q!s9'r3C2!ty%r!s9's3C1!/<t$s!s9't3C1!#:k$t!s9'u2C!sK%u!s8'v2C!sJ%v!s8'w2C!t=%w!s8'x3Hrz!s3$xi2y5Hlo!#Yw%yi2z3Hh!{+%z!/bv%>!#Y,$:O6i2{2R!sr%{!sx%i2|3R27!wO$|i2}3R26!s3$}!xZ+0!y$9i2~3R!{'&~!y/7!sS0303R24pB0130!sSE13R23!sS$1!sSE23R2!|`$32!sSE33R21!sS$3!sSE43R2!s3$34!sSE53R19!sS$5!sSE63R18!sS$6!sSE72R!t#%7!sRE82R!s~%8!sRC!s+${!sL=i393Hgr!ss$9i3:3Hm!w+%:!tTE;3Hm!w+%;!sSE<3Cmp!sS$<!u&Hj!syE=3Cfl!sy$=!sSE>2Cn!sR$>!tMHk!sLHl!sLHm!sLHn!sLHo!sLHp!sLHq!sLHr!sLHs!sLHt!sLHu!sLHv!sLHw!y0E?4Hms!s4$3?!sTE@3Hag!sS$@!sS=i3A5Hresv!sO$Ai3B2H!|e%Bi3C3H1!s3%Ci3D3Hv!|R%Di3E3H!sY&Ei3F2HI!s2$Fi3G4!ss+Gi3H2!s2&Hi3I2ms!s2$!sR$2Mi3J4reg!s:%Jo").
Qed.

End Walk.
End FXG.
