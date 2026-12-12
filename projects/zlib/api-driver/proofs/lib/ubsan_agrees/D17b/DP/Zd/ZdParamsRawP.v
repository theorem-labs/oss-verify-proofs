(*         (Part D, unit E, E7.5 P,           ): raw walks of deflateParams on the set-16 PLAIN image (AddrP
   f_deflateParams, 123 instructions, no trap), the twin of                     The plain build opens its 48-byte frame
   (ra, s0 .. s3) first, checks strm / zalloc / zfree / state / state->strm and the status (the rodata bitmask for
   57 .. 113, then 666, then 42), normalises the level, rejects strategy > 4 or level > 9 (unsigned compares), and calls
   deflate(strm, Z_BLOCK) (left to the caller: ZdParamsP's Section hypothesis ZD_BLOCK) when the strategy or the
   function class changes and last_flush <> -2. After it, rc, avail_in and `strstart - block_start == -lookahead`
   (64-bit, no trap), then both paths meet at + 0xdc: the level switch (slide_hash from level 0 with matches 1,
   CLEAR_HASH with memset (DP/F_memset) for matches 2, matches := 0 at + 0x1a0), the row stores at + 0x1ac and the
   strategy at + 0x1e0. slide_hash (AddrP f_slide_hash) slides head[] then prev[] with branchless loops. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateLz DeflateParams.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f, sx32_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRawU ZdResetRawU ZdReset2RawU ZdParamsRawU.   (* image free parts, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import ZdCellsP ZdFrameP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdParamsRawP () := KReplay.lz_vm "#$vkI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8ro_cellsC:!slU4D17b2DP5DPImg5psegs!vT>Z!v/I1K!v/;4list02I!ugZ5Cells4cell00K!skf5!tx<3nat!ud/!sE71C;!w9]2Zd<ZdParamsRawP>cfg_tab_bytesP!vaB1!z225Logic3and!ye]!v7%8!yc$_wf!sm[3Mem8!u;$_at!tZa;!tZ%!ss$C56Stdlib6ZArith6BinInt1Z2le!zq@1!s`<3add!sC=mul!yyg1C!#4W?7Z_to_bv!yao9cfg_fptrPC!y<76eq_indI!yxA0C!{b<appC4!vU&5Lists4List9app_nil_rK!z[<1!t`87and!ta6!sC%4True!#7s-!sB4!s{98!u]%_r!{/_3le8!ub+9micromega;ZifyClasses;rew_iff_rev!u782eq00!y~<6of_nat!sF=to!sF@3max!tpB5mkrel!vC9!u/%fl!siB6mkapp2K!uV;1!sfB3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!#7<?0!t6?@!w4%_!vs%_eq!vv<8max_spec!xB9or!xB>2ltI!tS5:ZM!uJ,!sW$!zK$00K!sRM3!sR6=Ring!sU+5Psatz02!s{N2!s{K6!s{N1!s{K4!sO67EnvRing3Pol!#?5-!#8,5!v076VarMap1t!sDB2!sD@1I!sD?!w|75Tauto8GFormula08I!uzC7!sQ'!zt7!su%5eK!#7T?uni!t\?4kind!wT8!t|36!sJF5!sJF3!sJF4K!v8L1!y6>5PExpr!{#F3Op2!spG3!sIE5!sIE!#G#=!wt$1!t~I3!sm<!#Jw&2!yL<8B!v^&!sH6!}i-CZ!sT$Checker_sou!z%?bool!#<x3!sF31!t@A=!t@0!sR6!|q&4find!#AL]U!#AL1U9ten_cases!#;P+!#@L$7ListDef6firstn!sE;5skipnK!#Q-C!#CxAD!#Cx%_obligation_1!u_oA!#HK$eq_unsigned!uH;3map!t{A;bv!sl,!#Eym!tr&at_slice_!#=k35Peano2le!#E_33Nat!#I064Znat5Nat2Z6inj_le!sH+5!sG$8!sy$Na!shG7inj_add!#G';6length!#J@f3!xkeReset2RawU8cfg_good!s{tlazy!s{tnice!s{o9cfg_chain!#6aC!#?e%5!sOK7!#Jfa2C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t:_7mem_inv!#JQ<pow!#K6<modulo!{?g2!u<W2E16MemRel5!#]m$!v$^5wr!#W&]!#_E%w_!tV`8PropExec6v_addi!#6n@9bv_!#7Z&!yD9?!s<2>!yT$!sE+=ov_read!#Y'$!#?#C1!zSI4zext!u0A:bv_extract!#H~=N!t@=!uO36BvBase@le!uB%_to_word!y#_4zx32!#]&`6c!#\}$!~ka4!sf_@zext!w3'_!ss^!{H$@!#gg&!yN%!#`Bb7cell!sld5csize!#]U;sym!v__2wa!vQ`=wa_of_!#`I&!tt78eq_tran!#c><9add_assoc!tZ`D!#B}&!t]'!#@E$!}a?6!sK'!~YHsext!#5Sc9b_add!sq`StepFast<sf_load_goal!std;sf_evt_step!#F_n;slide_postP!{q\Frame3mkR!wFd7seg_romK!xb@5Instr5instr06!sRHmsize!#Q`=!#Oz$!#6r[6MState2MSK!zlItree02!sSO1!#<XY:fetch!#:1$!shY8is_ecall!#Sx<prod00I!w|M!#TL=!sr$!#>/BDecodeC:d!s-$_any!|qd?sf_install!}o$K!vLY>machine_result01!v4A3Sem4core00K!sOJ!#ACI9bvmap_setI!#C&Y!u@'state!#wW\!w$+7s!#l3%!#9?ZExec3evt!#<C^8load_u64!#3>M4!#5/c6v_slli!#L=<shift!v8\7ZBridgeBinr64!#XY'_lit!syc6zr!sm$!#Q549SatDivModCZ_mod_nonneg!s,&!ua<>pow_pos!sNC:pow!sJ&!#bfH!#cxE7C!|rD5al!y3Kaluop03!y3d8alu!y5$!#;=M9!}Dd8sf_congT!tDN8!v6N1!v6iaddi!spd5!#Dx$!#3~Z!vQ$!#F?6!#}L\!#A%+!u[&!wLN:!#4=gr!#4=Cr!sF<4land!#3`bA!#4U-_land!ytN7!}+jrl!ythsub!#]^<opp!vJc9zr_!wZ&!spb;zr!w2$_li!$'4=sub!wSN2!{li!tC$!#7iB4!sIE6!$3loshp_loop!#4~[!#M6$:munch!#A6_!so&wmono!so%!#oQn!#Op$!#YY$none!#Ova5!uf$!sjb!ua$!#s{n4slid!tcaB!#\w'transpor!#\3a:!st%size!tha=disjoint_from!y3o=!tq$2_!xB$P!|mx2!ura?wr_at!wYf!xR&w!xR3!$+\E!#3$a;!#3$$!#_u$!sp`<!sp%weaken!sqa7outsid!#cj83not!#d'8or!$@w;5Fals!#{v4!sC%9!sC$_in!}[b6sub_fp!wWb!#6h$!wW`!#>c-lu!#peEconca!#cPd5b_lu!#JoN1!#M1D2w!#UZ[!#^_%6w0!#P[$!#W7W8store_ok!sfZ<write_to_mem!#r>Q=Z_to_!#rC&!#PUElow32C3!x]%7tac!tP$f_equal_hel!z[\!#jn$!#4P'!v3'!#y9b>!so%!#ts$4'!z@\!#Pn&=sf!tj&goal!zHN7!tId@!#`Y,!tQ$!v7a!w1+boun!#PT`D!$%'%!v8&!#wK`!sx$A!xw4!ucj!|;$!#6?[!$Y[+_up!#{S\TacA!uN%lb_of!wHa!st-u!sti5dfact!sh_?!xw&tx_intr!$-O[3Tac4ib!$Vz<!#4$%!ud`ib!yu^3Tac9!ud+!sl_6wds_okI!uA_wdesc!$e4\!sj-1!uA_>!#C0%rite_w!#A'a!#@>%!}o%!#|IDn!#|nEnot!#>VF!uz\!#>V&ret_pc!slb;!sl%_fol!#7L`@!#`q&lit_self!#Xw;7add_0!#a=\!#AN'1_lit!#;kM!$/s\Exec8evt_done!$^$9x!$k@92ex!$[V=?!#o'$_mul_pow2!$A$n;lsl32_srl3!$Jdo;zx32_smallP".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* image-free pieces of the U walk, by their U names *)
#[local] Abbreviation land_pos64 := ZdParamsRawU.land_pos64.
#[local] Abbreviation land_neg64 := ZdResetRawU.land_neg64.
#[local] Abbreviation zx16_smallP := ZdParamsRawU.zx16_smallP.
#[local] Abbreviation zx32_smallP := ZdParamsRawU.zx32_smallP.
#[local] Abbreviation slid := ZdParamsRawU.slid.
#[local] Abbreviation slid_range := ZdParamsRawU.slid_range.
#[local] Abbreviation slide_word := ZdParamsRawU.slide_word.
#[local] Abbreviation lsl32_srl31 := ZdReset2RawU.lsl32_srl31.
#[local] Abbreviation cfg_good := ZdReset2RawU.cfg_good.
#[local] Abbreviation cfg_lazy := ZdReset2RawU.cfg_lazy.
#[local] Abbreviation cfg_nice := ZdReset2RawU.cfg_nice.
#[local] Abbreviation cfg_chain := ZdReset2RawU.cfg_chain.
#[local] Abbreviation cfg_row_range := ZdParamsRawU.cfg_row_range.

(** refute a zified unsigned compare of an int argument, whatever form the walker left it in *)
Local Ltac uland K :=
  first [ lia | rewrite land_pos64 in K by lia; lia | rewrite land_neg64 in K by lia; lia
        | match type of K with context [Z.land ?w 18446744073709551615] =>
            destruct (Z_lt_le_dec w 0); [rewrite land_neg64 in K by lia | rewrite land_pos64 in K by lia]; lia end ].
Local Ltac ubt K := br_t_by K ltac:(uland K).
Local Ltac ubf K := br_f_by K ltac:(uland K).

(** put a register value the walker computed into the form [y] the next lemma states (some [Z_to_bv 64 x] of the goal
    with [x = y] by lia, x not already y) *)
Local Ltac z2bv_to y :=
  match goal with |- context [Z_to_bv 64 ?x] => tryif constr_eq x y then fail else replace x with y by lia end.

(* ===================================================================== *)
(** ** the entry: the frame, the state checks *)

(** on an accepted status, the walk reaches + 0x84 (li a3,-1) with the frame stored and nothing else written *)
Lemma dpp_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ZdRawU.dstatus_ok st ->
  (forall (m0 : mem) (j : list byte) (a3' a4' a5' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -48) ->
     rw_cells psegs m0 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2
                a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x84))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateParams) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold ZdRawU.dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 48%nat ST.
  (* addi sp ; five sd ; mv s1,a0 ; li a0,-2 *)
  do 8 zstep.
  (* beqz strm ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; ld strm ; beq *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_t B4. try clear B4.
  (* + 0x60: lw a3 = status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a3' a4' a5' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2
                 a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x84))) fc None M0 (seg_rom psegs)))
      by (intros a3' a4' a5'; eapply K; eassumption)
  end.
  unfold ZdRawU.dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range; not 666; is 42; j + 0x84 *)
  1: { zstep. zstep. zstep. br_t B5. try clear B5. zstep. zstep. br_f B6. try clear B6.
       zstep. zstep. br_f B7. try clear B7. zstep. apply TAIL. }
  (* FINISH 666: out of the bitmask's range; is 666 *)
  7: { zstep. zstep. zstep. br_t B5. try clear B5. zstep. zstep. br_t B6. try clear B6. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B5; try clear B5;
       zstep; zstep; zstep; zstep; zstep; br_f B6; try clear B6; apply TAIL.
Qed.

(** the epilogue at + 0x44: the four callee-saved registers and ra back from the frame, a0 returned *)
Lemma dpp_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     ra' s0' s1' s2' s3' : word) (lo : Z) (j : list byte),
  stk psegs m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x44))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros ST LOSP FR. pose proof (proj1 ST) as LO0.
  do 7 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** configuration_table on P: the row of a level, as the walk reads it *)

(** the block function a row names on P *)
Definition cfg_fptrP (l : Z) : Z :=
  if l =? 0 then AddrP.f_deflate_stored else if l <=? 3 then AddrP.f_deflate_fast else AddrP.f_deflate_slow.

Lemma cfg_fptrP_range : forall l, 0 < cfg_fptrP l < 2^63.
Proof. intros l. unfold cfg_fptrP. destruct (l =? 0); [|destruct (l <=? 3)]; lia. Qed.

Lemma cfg_fptrP_eq : forall l1 l2, cfg_fptrP l1 = cfg_fptrP l2 <-> DeflateParams.cfg_func l1 = DeflateParams.cfg_func l2.
Proof.
  intros l1 l2. unfold cfg_fptrP, DeflateParams.cfg_func.
  destruct (l1 =? 0), (l2 =? 0); [| | |destruct (l1 <=? 3), (l2 <=? 3)]; try destruct (l1 <=? 3); try destruct (l2 <=? 3);
    split; intros H; first [reflexivity | discriminate H | lia].
Qed.

(** deflate.c's configuration_table as the P image holds it (.data.rel.ro, read through the overlay: the callers get the
    cells from prelro_cells0 with P_zmisc.ro_CB_pristine) *)
Definition cfg_tab_bytesP : list byte :=
  match image_bytes psegs AddrP.d_configuration_table 160 return list byte with Some b => b | None => [] end.
(*     (         , G08 speed;            's finding on the U twin, as         's ZdReset2RawP          cfg_tab_bytes): the
   `return` annotation spares the elaborator's return-type inference (2.16 s in zr13) *)

Lemma bytes_at_slice_pp : forall m a bs off k,
  bytes_at psegs m a bs -> (off + k <= length bs)%nat ->
  bytes_at psegs m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Lemma cfg_fptr_cellP : forall (m : mem) l, ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytesP] -> 0 <= l <= 9 ->
  ro_cells psegs m (AddrP.d_configuration_table + l * 16 + 8) [C8 (Z_to_bv 64 (cfg_fptrP l))].
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsRawP ()) [] "#$`Vp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003;S1=g004AS1>f1g005IS1?!tC/5gS1@!tZ1@!s%1!s>/!tm&A!s,%BO1!s$=S1Cg006LS1Dg006lS1Eg0081g0096S1FQ!s%~!s%~!s%~!s%~!s%~!s%8g009US1G!xw%H!y-1IO1!s$~!s$~!s$~!s$@S1Jg00:4S1KO2g00;OS1LQ1EO1O3S1MO4g00;oS1Ng00<JS1OQ1MO1S1Pg00=QS1QQ1>f2Q!}G$>VS1R!sF&SO4Q!s[$?`S1Tg00@<S1Uf2O2S1VQ1Tf2Q1?!~V$4O1S1WO1S1XO2S1YO2Q1=Q1>f4g00@ZS1ZQ1Z!t/%A7S1[f3!s`$6O1S1\O2O!so%5O1S1]O2S1^Q1DQ!~o$ATS1_g00BYS1`Q19g00C?S1af3O1O2O1Q!u`+O4!#56$f0Q1PQ!uK%5Q1CQ!u>&Q1TQ1Uf5O2Q1Tf5Q1XO2!vM$DUS1bg00E1S1cQ1;O1S1dg00EQS1eQ1;Q1K!t4$!s?$fO3Q1d!t,&8Q1Cf0O4i201lpB0120f1Q1Kg00EnS1g!sc%O2O6!sW&7!t^$K!wX$FLS1hQ1O!ua%Q1_Q!uW$Q1af7O1O2S1i!uU/S1jO1S1k!tI,!vr&Q1[f7Q1\O2S1lO2Q!v`%mQ1RQ1jO1O4S1ng00Fg!uw&7O2S1oQ1Tf7!uz$!xQ%GDS1pQ1pO2Q!sC%8!sC&hQ!s>$g00G`S1qQ1qO4i212H0!ug$1i221H!s1$2f1O5Q1keg00H<S1rQ!ve$HZS1sQ1iO1S1t!vZ,9!u708!u7&u!u7+vf0O4!vr%g00IZS1wg00JES1xQ1<!ye+J_S1yg00K?S1z!s<$l!sg&{O1S1|O1S1}O2S1~Q1mO3S20Q!sg1K_S21Q1UQ1{O2S22O2S23!sR$g00L<S24!sT$<!s]%O1Q1<f0i231x!tk$3!s>-Q1<g00La!s9%f1f0O3O1i241y!sR$4!sX'~Q23g00M?S25!t+'!s%/Z!t3$!sT'!s19Z!t?+MeS26!s1%N?!s<+NbQ1Z!tR$2O4O2i251m!sb$5i261n!s1$6!wD$CQ!se$Q1CO2Q1}Q22g00OFS27g00OkS28!ti-y!s%$!ta828!so'yf0O1O2!sI'|Q22Q27Q1<Q!sr,z!sl0y!sC$1Q1Uf0!s_'S29g00PJS2:Q1{Q1{!t,'{O2O<O<OBQ1mQ1m!s='mO2O<g00Q7S2;!x@'g00QYS2<!{L%R3S2=!sA'!xw&22Q1{O3!{o$!|1${Q1U!sD0UO3O2O2!tn%!w@$u!yz%2>O2Q1<p-0!s%%!uR'Dg00ROS2?g00S;S2@g00SgS2A!sD$HO2S2Bg00TPS2Cg00U<S2D!t;$!sG%GO2S2EQ2B!zB$UeS2FO2S2!s=$HQ1DQ2?Q!s/,CQ!sc$g00VQ!s-%W:!s-&[!#Bp$2!sq$Q2EO3Q2FO2Q1LQ2?O1O3O3O3Q1c!s4$g00X9!s_%XWQ1<f2O2f1g00Y5!{G$O4S2Ig00YSS2J!s8$g00Z1S2Kg00ZUS2L!s;'[@S2Mg00[_S2NQ2Ng00\?S2Og00\_S2PQ!sQ&Q2MQ!sG$Q!sB$]CS2Q!sB;gS2R!sB7f4O6g00^KS2S!sb:^oS2T!uO%_ZS2U!w&$3O2S2Vg00`=S2Wg00`dS2X!sL%aG!wS$!sO%2!vb&S2Yg00ajS2!}0%\O2O3S2[Q!s6&!x~$\O3S2]O4g00bMS2^O7O7S2_Q!uN9Q!u%9Q!t|$Q2]g00bmS2`!t1'UO2S2aO4Q2^O7Q!v-:5O6S2bO7O7g00cTS2cQ2NO1Q2K!t:9!thWaQ2`Q2Y!tXB6O6S2dO7Q!tQ+!s{@X!s+$!u`%CO2S2eQ2VO3Q2W!sB'!s+%eQ2[O3Q2\O3!tO&O8O8g00d6!t,,OO2S2fg00dXf0f2Q26g00eJS2gg00ejS2h!~@%!s6$fJf0f!~?$hO3dg00g!#3W$Uf1O3O4S2ii274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#5+$;i2<4__p!sB%<i2=4__p!sB%=i2>4__p3!s4$>!#3]22<Q1Nf!#4G%f0Q1ZQ1[f1!zI$!z>&jO!{>$k!#4y%2j!yK$f!#4m$1NQ1V!#A6$!#;H+!un$1^O3!#As$!s++12:!s+$;!s+$<!s+$=!s+$>f0Q1Tf:!#>^%!#;1$Q1UO3Q!#6Z%!tf$:!tf/lO2f:f1f2f4O7i2?7__arith!vM$?i2@2z0!s2$@!s+$1O4Q20Q1b!tu+Q1yQ1zQ2>O1S2mO1O2!sA$QQ1>f:f0Q1s!#At+9!#DH$S2nO4i2A1z!vm$Ag00gUf8!xW%!#=e%f8!u/&!s6-?!~O%!s;4!~g&1S2o!sC5!#RZ'2p!sC54O1S2q!s[8!s{,rO1S2s!sK5AO1S2t!sc8!tC,uO1S2v!sK2]O3!s3,X!#:b$!s$1!sU,9!u~29!u~79Q!uq19Q!ud19Q!u\19Q!uG19Q!u?19Q!u&19!u&/9!u&8!sC$dg00hkS2wQ1;Q1Ig00iJS2x!s4$zQ2lO1S2yQ1DQ1;g00ihS2zQ1:Q1Ug00jKS2{!s4%!#7g$|!sO%Q!s/l!t:%?!#Xa&!#Y#&2u!#Nq/2}Q!tV%2}O2O3!sc43O1!sG&!wO'!t|$~!ta]2q!t@'q!sr$30!sN3!s85!t^&]!tY']!s`%1!s`L?!#\%0W!ux-32!s|&32!s|%!u{52!vT&S34!sR'4!sR%5!uQ1o!uQ'o!sE%6!vEW!u;;2s!t+'s!wq/!u`2\!vB'!#>W$37!t,4!vT5!sr'!uE+!u/rt!u/'t!u/>?Q17O1S38!w%'8!u7%9!t549!u7~!u72!s867!s8E!uH,BO1S3:!uH':!uH%;!sM4!}V$2rO1S3<!z#%=!sZ'=!sZ%>!uOa1!u=F!w/G!u1'!t^~!t^'!}p08!v4%?!v4'?!v4%@!sm4@!u%~!u%39!tLE!s/,~!t^s!tLF!t$,!#7V3!{?+!t^~!tL4!t^?7!t^mf!#P_$!s$~!s$~!s$~!s$LS3AO3O3!#FL/:!#FL$O3f!#]P%f:!#C2$1r!#Kk$!s+$!#cd&0O2Q1Tf0!#cd%!#Ae$Q!#A`&Q!#A[+jO1Q!t<61!t<'i2B2HlpB112BpB0120S3B!t6+!#Xp%!s1%XO2S3CO2g00k>S3D!t=61ZQ1[!sS$!#J2&!tM+S3E!tP/Q1U!#I5%3FQ26Q1c!#O8$1D!ud'!#Xx$}!s8'!#Ab%!sF2!s/B!#P5$!w?/G!s1&!vQ%c!#Wq&l\S3H!u;$<g00m8Q1:O1S3IQ3EO4Q!sA'Q3IQ3FO4O3dO!#N{$Bf;f0f5O7!s4$2f0O1!#Ff+:!#H'6:!#H'1:!#H'1:!#H'1:!#H'1:!#H'1:!#H'1:!#H'-:!#H'8!sS+;!tp7;!tp2;!tp2;!tp2;!tp2;!tp2;!tp2;!tp/;!tp6!sA$d!yu;f<!#Q$,3J!{F9<!|\4<!ua-!|a&!yi&!{V0!#HS&!s6$!z2'!|r%!{X?!sP'!{]6K!{]1!t/&!{b&L!{b532!s/'4!{k'oQ3GO3S3M!zy%S3N!uK$!s]&!z\0K!zm3L!zm1=f0f7!zm9<!xf2<!xf2<!xf2<!xf2<!xf2<!xf2<!xf/<!xf7!sQ+=!tY2=!tY2=!tY2=!tY2=!tY2=!tY2=!tY/=!tY4!s?$!z?=>!xV6!z<0>!z<4>!uG%!z7%2o!z202o!z,%2o!z$F2o!y{8O!y{02o!yv'PQ!yB>O!yB3P!yB1?f0f9!yB9>!wW2>!wW2>!wW2>!wW2>!wW2>!wW/>!wW5!sO+?!tG2?!tG2?!tG2?!tG2?!tG2?!tG/?!tG2!s=$!xv=@!xvC@!xv4@!u5%!xv&p!xv1p!xv&p!xvGp!xv8Q!xv1p!xv'R!xv?Q!xv3R!xv1Af0f;!xv9@!wE2@!wE2@!wE2@!wE2@!wE/@!wE3!sM+A!t52A!t52A!t52A!t52A!t5/A!t50!xRBB!xRCB!xR4B!t{%!xR&q!xR1q!xR&q!xRGq!xR8S!xR1q!xR'T!#9B5:!s/'=Q!#94+U!xx<S!xx3T!xx1Cf0f=!xx9B!wY2B!wY2B!wY2B!wY/B!wY1!sK+C!s{2C!s{2C!s{2C!s{/C!s{-!xTBD!xTCD!xT4D!ti%!xT&s!xT1s!xT&s!xTGs!xT8V!xT1s!xT'WQ!x->V!x-3W!x-1Ef0f?!x-9D!vy2D!vy2D!vy/D!vy/!sI+E!si2E!si2E!si/E!si+!wbBF!wbCF!wb4F!tW%!wb&t!wb1t!wb&t!wbGt!wb8X!wb1t!wb'Y!wb?X!wb3Y!wb1Gf0fA!wb9F!vg2F!vg/F!vg,!sG+G!sW2G!sW/G!sW&!w>BH!w>CH!w>4H!tE%!w>&v!w>1v!w>&v!w>Gv!w>8Z!w>1v!w>'[!w>?Z!w>3[!w>1If0fC!w>9H!vU/H!vU'!sE+I!sE/I!sE$!vrBJ!vrCJ!vr4J!t3&!#Ky$]!#Kt0]!vr%1]!vrF1]!vr8\!#Ke0]!vr']!vr?\!vr3]!vr1Kf0fE!vr0!uC+X!uC,X!uC&3C!u;$X!u;GX!u;8^!u;1X!u;'_!u;?^!u;3_!u;Bn2001000010211000!s'$!sF~!sF51!sF~!sFZi2C1opB212C!{d92m!{P78!{P'Q1b!|A?9!x_,S3`O1S3a!su+!$>b&;!sR$CQ1yQ2yO1O2!$>R/mbf:Q1CQ3AQ3aQ1If2Q1wg00o@S3bg00oZ!s>%O2S3cQ1J!|b&Z!$7n%3`O2S3d!tP&e!#uB2!#mg$!#uB&fO2Q24!$:]%3bQ1yQ1Tg0101Q3cQ3eQ25Q28!s%&!$'u$1<g010S!$;y&yQ1Zg0113Q3aQ3d!$;VC29Q2:Q3`Q3`!$;#%3`O2O<Q1IQ1]!$;:&]O2OBQ1JQ3f!sL'f!sL$!$;H$3`!#5-%N!$'b%!s7$!}j$Q3dQ3`O!$;>+3`!$;>-3d!$;>22lO!$;38Q2?Q2@!$9|$Q2B!$9^%GO!$9^,!$9Z&Q2IQ!$93%!$4?;!$8m7Q!$6C=b!$3_AVQ2WQ!$66'O7!$4@-!$5kPd!t8BYQ!$7S+XO2!t@+!$5XOVQ2\O3!sp,!x?$!$5?+Q2fQ2i!$47$!$4'$!$3z$!yP$:!s+$;!s+$<!s+$=!s+$!$3R62kQ1Nf!#;,&0!x],1Nf5Q!$O&$TQ1Zf!}[%!tV$!$3'QQ1Uf<!sn%3J!yt%!zE&JO2f<f1f2f6O!u=%?!$2^13bQ3cg011VQ1;Q3AO2O2eO7Q2nf0O6!sM$2Q1v!s3/!$Nk$tQ!$Nc$!$N<$t!$N<$neO4i2D2BA!sS$D!v4$!#j7$Di2E2_!$L1$E!$GW$n21!#5g&12!s/$!#6,&!#4'$!s+$5o").
Qed.

Lemma cfg_row_cellP : forall (m : mem) l, ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytesP] -> 0 <= l <= 9 ->
  ro_cells psegs m (AddrP.d_configuration_table + l * 16)
    [C2 (Z_to_bv 64 (cfg_good l)); C2 (Z_to_bv 64 (cfg_lazy l)); C2 (Z_to_bv 64 (cfg_nice l)); C2 (Z_to_bv 64 (cfg_chain l))].
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsRawP ()) [] "#%$pp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003;S1=g004AS1>f1g005IS1?!tC/5gS1@!tZ1@!s%1!s>/!tm&A!s,%BO1!s$=S1Cg006LS1Dg006lS1Eg0081g0096S1FQ!s%~!s%~!s%~!s%~!s%~!s%8g009US1G!xw%H!s,%I!y1,JO1!s$~!s$~!s$~!s$@S1Kg00:4S1LO2g00;OS1MQ1EO1O3S1NO4g00;oS1Og00<JS1PQ1NO1S1Qg00=QS1RQ1>f2Q!}J$>VS1S!sF&TO4Q!s[$?`S1Ug00@<S1Vf2O2S1WQ1Uf2Q1?!~Y$4O1S1XO1S1YO2S1ZO2Q1=Q1>f4g00@ZS1[!t+%A7S1\f3!s]$6O1S1]O!st$^Q1DQ1Eg0126S1_g00BYS1`Q19g013;S1af3O1O2O1!sO%Q1_Q!sE'4PS1b!sE=5eS1c!sE=7:S1d!sE,!vU'!s$&4!#64$f0Q1QQ!vF%5Q1CQ!v9&Q1UQ1Vf5O2Q1Uf5Q1YO2!wH$DUS1eg00E1S1fQ1;O1S1gg00EQS1hQ1;Q1L!t:$!s?$iO3Q1g!t,&8Q1Cf0O4i201lpB0120f1Q1Lg00En!s`%O2O6!sT&7!t[$L!xP$FLS1jQ1P!uZ2Q1af7!ut8Q1b!s@<c!s@<d!s@,!vK1S1kO1S1l!u?,[!tl$\f7Q1]O2S1mO2S1nQ1SQ1kO1O4S1og00Fg!ve&7O2S1pQ1Uf7!vh$!z:%GDS1q!w2$!s+2qO2S1rO2S1sO2S1tO2Q!sd%8!sd&j!sM$tg00G`S1u!s7'sQ!s2,r!s2-q!s2$uO4!s$%i212H0!wH$1i221H!s1$2f1O5Q1leg00IZS1vg00JES1wQ1<Q!{L'J_S1xg00K?S1yQ1mO1S1zO1S1{O2S1|Q1nO3S1}Q!s\1K_S1~Q1VQ!vF$20O2S21!sR$g00L<S22!sT$<!s]%O1Q1<f0i231x!th$3!s>-Q1<g00La!s9%f1f0O3O1i241y!sR$4!sX'|Q21g00M?S23!t+'!s%/[!t3$!sT'!s19[!t?+MeS24!s1%N?!s<+NbQ1[!tR$2O4O2i251m!sb$5i261n!s1$6!y@$CQ!se$Q1CO2Q1{Q20g00OFS25g00OkS26!ti-x!s%$!ta826!so'xf0O1O2!sI'zQ20Q25Q1<Q!sr,y!sl0x!s:$~Q1Vf0!s_'S27g00PJS28Q1mQ1m!t,'mO2O<O<OBQ1nQ1n!s='nO2O<g00Q7S29!x@'g00QYS2:!{<%R3S2;!sA'!xw&20Q1mO3!{_$!{y$mQ1V!sD0VO3O2O2!tn%Q1\f8!|h%2<O2Q1<p-0p-0!uN'Dg00ROS2=g00S;S2>g00U<S2?!w]%SgS2@!sO$HO2S2AQ!s4&GO2S2B!z3$TPS2CQ!sW$Q2BQ2A!s<$UeS2DO2O2S2EQ1DQ2=Q2>Q!s}'VQ!s-%W:!s-&[!#DG$2!se$Q2BO3S2FQ!s~'g018P!s-%99!tN$]O2!sL$!t^'IO2O3Q!t@%!t='CQ2F!s9$Q1MQ2=!#42&Q1f!s4$g00X9!tM%XWQ1<f2O2f1g00Y5!|0$O4S2Gg00YSS2H!s8$g00Z1S2Ig00ZUS2J!s;'[@S2Kg00[_S2LQ2Lg00\?S2Mg00\_S2NQ!sQ&Q2KQ!sG$Q!sB$]CS2O!sB;gS2P!sB7f4O6g00^KS2Q!sb:^oS2R!uO%_ZS2S!v?$3O2S2Tg00`=S2Ug00aG!ww$!sD%2!wE&S2Vg00ajS2W!w,'O3S2XO4g00bMS2YO7O7S2ZQ!u09Q!tc9Q!t^$Q2Xg00bmS2[Q!t-&VO2S2\O4Q2YO7!scBTQ2UQ!sS+S2]O7O7g00cTS2^Q2LO1Q2I!sg9!tzW\Q2[Q2V!tj+!wT95O6S2_O7Q!tQ+!s{>g00`dS2`!t-$!uw%CO2S2aQ2TO3!uU$!sB%aQ2XO3!tI&O8O8g00d6!t#,MO2S2bg00dXf0f2Q24g00eJS2cg00ejS2d!~o%!s6$fJf0f2O2Q2dO3dg00g!#5'$Vf1O3O4S2ei274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#5[$;i2<4__p!sB%<i2=4__p!sB%=!#4#/2:Q1Of!#4e%f0Q1\f1!#4U%fO!zk$g!#57%2f!#57,f!#56$S2h!~H%OQ1Wf4!#5U'1[Q1C!uc$1^O3!#Bu$!s++12:!s+$;!s+$<!s+$=f0Q1Uf:!#>K$!#6k%\f:!tY&iO2f:f1f2f4O6i2>7__arith!v#$>i2?2z0!s2$?!s+$1O4Q1}Q1e!tZ+Q1xQ1yQ2<O1S2jO1O!#=5$RQ1>f:f0Q1hQ1;g019bS2k!#Bi+9!#As&hQ1;Q!s@,b!s@<c!s@<d!s@,i!#Bd'2lO4i2@1z!wa$@g00gUf8!y=%:!w1&8!w1$!s60?!#3-$!s;4!#3F%1S2m!sC5!#UK'2n!sC54O1S2o!s[8!s{,pO1S2q!sK5AO1S2r!sc8!tC,sO1S2t!sK55O1S2uO3!s;,Y!#<#$!s$1!s],9!v-29!v-79Q!uy19Q!ul19Q!ud19Q!uO19Q!uG19Q!u219Q!u&-9!u&8!sC$gg00hkS2vQ1;Q1Jg00iJS2w!s4$yQ2iO1S2xQ1D!z=$0ihS2yQ1:Q1Vg00jKS2z!s4%!#8N${!sO%Q!s/l!t:%?!#[Z&!#[x&2s!#Qg/2|Q!tV%2|O2O3!sc43O1!sG&!wO'!t|$}!ta]2o!t@'o!sr%~!sN4~!s`:u!s`'u!s`$30!s`K!#_3,!s%$X!ux-3!uW'3!uR%32!sa6!vT%S33!sR'3!sR%4!to1m!to'm!sE%5!vEX!uu;q!t+'q!wq/!u`2]!wu'!#?>$36!sN3!vT5!uh+!uE+!u/rr!u/'r!u/>?Q17O1S37!w%'7!u7%8!t}48!u7~!u73!s84!vo6!s84!uH,BO1S39!uH'9!uH%:!sM4!}V$2pO1S3;!z#%<!sZ'<!sZ%=!uO`!xb6!u=5!w/G!u1'!t^~!t^'!}p08!v4%>!v4'>!v4%?!sm4?!u%~!u%38!tLE!s/,}!t^s!tLF!t$,!#7V4~!t^~!t^&!tL4!t^>!xn+!t^f!#Ba'!s$~!s$~!s$~!s$JS3@O3O3!#Fe3af:!#G[;!s@;c!s@<d!s@,!wx-f0!#BW%:Q1VO3g00H<S3A!#Me$!s+$!#fk&0O2Q1Uf0!#fk%!#Bq$Q!#Bl&Q!#Bg+fO1Q!uH<1!uH<!s@;c!s@<d!s@,!uH-i2A2HlpB112ApB0120S3B!u=+!#N7%!s1%YO2S3CO2g00k>S3D!uD61\!sP$]!t5$!uL%S3E!uO5Q1V!uP;!sA=c!sA=d!sA-!#LR+3FQ24Q1f!#S;$1D!wm'!s/bM!sv$O3S3GO!zZ1!xU%f!#[]&l\S3H!v8$<g00m8Q1:O1S3IQ3EO4Q!sA'Q3IQ3FO4O3dO3!wI$Af;f0f5O7!s4$2f0O1!#Iv+:!#K;6:!#K;1:!#K;1:!#K;1:!#K;1:!#K;1:!#K;1:!#K;-:!#K;8!sS+;!tp7;!tp2;!tp2;!tp2;!tp2;!tp2;!tp2;!tp/;!tp6!sA$!}871\f!#^#$S3J!}B?<!}B<!s@;c!s@<d!s@,!#3d6<!v`-!#3d%!#L\%!}R0!#Lb&!s6$!sG&!#3u%!}T<!sM'!}Y1K!}Y7!t,&!}^<!sF@c!sFBd!sF3!}m-L!}m52o!}@3!s86u!sJ6!}Z@!}:1K!}K3L!}K1=f0f7!}K9<!{D2<!{D2<!{D2<!{D2<!{D2<!{D2<!{D/<!{D7!sQ+=!tY2=!tY2=!tY2=!tY2=!tY2=!tY2=!tY/=!tY4!s?$!|u:>!z51!|r6>!|r<!s@;c!s@<d!s@,!|r7>!vF%!|m%2m!|h02m!|c%2m!|^C2m!|Y3M!|Y62m!|T<!sA<c!sA=d!sA-!|E-N!|EHq!#:q3]!|W6!|ENM!|E3N!|E1?f0f9!|E9>!zZ2>!zZ2>!zZ2>!zZ2>!zZ2>!zZ/>!zZ5!sO+?!tG2?!tG2?!tG2?!tG2?!tG2?!tG/?!tG2!s=$!{y:@!{yD@!{y<!s@;c!s@<d!s@,!{y7@!v4%!{y&n!{y1n!{y&n!{yDn!{y3O!{y7n!{y=n!{y=n!{y=n!{y6P!{yHr!s8337!s86!{y,S3Q!{|DO!{|3P!{|1Af0f;!{|9@!zK2@!zK2@!zK2@!zK2@!zK/@!zK3!sM+A!t52A!t52A!t52A!t52A!t5/A!t50!{X?B!{XDB!{X<!s@;c!s@<d!s@,!{X7B!uz%!{X&o!{X1o!{X&o!{XDo!{X3R!{X7o!{X=o!{X=o!{X=o!{X6S!#ArX!#8S41]!#8SNR!{U3S!{U1Cf0f=!{U9B!z62B!z62B!z62B!z6/B!z61!sK+C!s{2C!s{2C!s{2C!s{/C!s{-!{1?D!{1DD!{1<!s@;c!s@<d!s@,!{17D!uh%!{1&q!{11q!{1&q!{1Dq!{13T!{17q!{1=q!{1=q!{1=q!{16U!{16u!ze7!#74DT!z]3U!z]1Ef0f?!z]9D!yP2D!yP2D!yP/D!yP/!sI+E!si2E!si2E!si/E!si+!z9?F!z9DF!z9<!s@;c!s@<d!s@,!z97F!uV%!z9&r!z91r!z9&r!z9Dr!z93V!z97r!z9=r!z9=r!z9=r!z96W!z9J!#>d2>!s86!#6DMV!ze3W!ze1Gf0fA!ze9F!yj2F!yj/F!yj,!sG+G!sW2G!sW/G!sW&!zA?H!zADH!zA<!s@;c!s@<d!s@,!zA7H!uD%!zA&t!zA1t!zA&t!zADt!zA3X!zA7t!zA=t!zA=t!zA=t!zA6Y!zAG!#F#5!zA4!s/,!#[B&!#cG&!zVLX!zV3Y!zV1If0fC!zV9H!ym/H!ym'!sE+I!sE/I!sE$!z2?J!z2DJ!z2<!s@;c!s@<d!s@,!z27J!u2%!z2&u!z21u!z2&u!z2Du!z23Z!z27u!z2=u!z2=u!z2=u!z26[!z25!yxG2m!yx3!sF2o!z2VZ!z23[!z21Kf0fE!z20!w\'!y[$!#de%Y!w\&3C!w_$Y!wTC1Y!wT3\!wT61Y!wT<!sA<c!sA=d!sA-!wT-]!wTG!wB:!wYC1]!wYV\!wY3]!wYBn2001000010211000!s'$!sF~!sF51!sF~!sFZi2B1opB212B!#5B82j!#56<8!#56;!s@;c!s@<d!s@,!#56,Q1e!#6~;9!|+$S3^O1S3_!tt+!$b4&;!$F2+2xO1O2f0O!$[K$0g00mbf:Q1CQ3@Q3_Q1Jf2Q1vg00o@S3`g00oZ!s>%O2S3aQ1K!#6@$1[!$W-%3^O2S3bQ2uO2S3c!$0K&!s%'!$3b$!$;=&dO2Q22!$Yu%3`Q1xQ1Ug0101Q3aQ3cQ!$Z^%6!$Z@,<g010S!$[9&xQ1[g0113Q3_Q3b!$ZnC27Q28Q3^Q3^!$Z?%3^O2O<!va$u!s9&2uO2OBQ1KQ3d!sL'd!sL$!$Z`$3^!#;c%O!$Ji%!s7$1w!sO$bQ3^O!$ZV+3^!$ZV-3b!$ZV22iO!$ZL+!$ZO-Q2=Q2E!$Wz+Q!$Wv%Q2GQ!$WO%!$Rg;!$W17Q!$T}=_Q!$Sn$Q!$SiY!$S<86O6!$T+AVQ!$U{+YO2!$Ri&!$SnH!$SM&T!sh&!$Bq$!sx,!wz$!$Sc+Q2bQ2e!$R[$!$RO$!$RF$!y3$:!s+$;!s+$<!s+$=i2C4__p!#65$C!wg32:Q2gQ1Of3Q!$Q['f5Q!$oT$UQ1[f2!#?E$3dO2!$QXF!s+$Cf0!#@%$f<!sn%3J!yU%!y~&JO2f<f1f2f6O!u;%>!$QN13`Q3ag011VQ1;Q3@O2O2eO7Q2lf0O6!sM$2!~^&2<!~Y$!s;+oeO4i2D2BA!s8$D!uo$!$,E$Di2E2_!$il$E!$f=$n21!#64&12!s/$!#6R&!#3Q$!s+$5o").
Qed.

(* ===================================================================== *)
(** ** + 0x84: the arguments, the function classes, the flush test *)

(** [nl] is the level after Z_DEFAULT_COMPRESSION -> 6; [lv0] / [st0] / [lf0] the state's level, strategy, last_flush.
    Three exits: bad arguments (+ 0x44, a0 = Z_STREAM_ERROR), the flush (deflate(strm, Z_BLOCK) called, ra = + 0x140,
    s2 / s3 = level / strategy), no flush (+ 0xdc, a1 / a2 = level / strategy). Nothing is written. *)
Lemma dpp_args : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s pv level strategy nl lv0 st0 lf0 : Z),
  0 < s -> s + 2^13 <= 2^64 ->
  -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 -> nl = (if level =? -1 then 6 else level) ->
  ro_cells psegs m (s + AddrP.o_deflate_state__level) [C4 (Z_to_bv 64 lv0)] -> 0 <= lv0 <= 9 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strategy) [C4 (Z_to_bv 64 st0)] -> -2^31 <= st0 < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__last_flush) [C4 (Z_to_bv 64 lf0)] -> -2^31 <= lf0 < 2^31 ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytesP] ->
  ((nl < 0 \/ 9 < nl \/ strategy < 0 \/ 4 < strategy) ->
   forall a1' a3' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1' (Z_to_bv 64 strategy)
                a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x44))) fc None m (seg_rom psegs))) ->
  (0 <= nl <= 9 -> 0 <= strategy <= 4 ->
   (strategy <> st0 \/ DeflateParams.cfg_func lv0 <> DeflateParams.cfg_func nl) -> lf0 <> -2 ->
   forall a3' a4' : word,
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x140))) sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv)
                (Z_to_bv 64 pv) (Z_to_bv 64 5) (Z_to_bv 64 strategy) a3' a4' a5 a6 a7
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_deflate) fc None m (seg_rom psegs))) ->
  (0 <= nl <= 9 -> 0 <= strategy <= 4 ->
   ((strategy = st0 /\ DeflateParams.cfg_func lv0 = DeflateParams.cfg_func nl) \/ lf0 = -2) ->
   forall a0' a3' a4' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0xdc))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 level) (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x84))) fc None m (seg_rom psegs)).
Proof.
  intros until lf0. intros SR SH LR STR Enl CLV LVR CST STR0 CLF LFR CTAB KBAD KCALL KSW.
  (* + 0x90 on, with the level normalised *)
  assert (REST : -2^31 <= nl < 2^31 ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
               (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x90))) fc None m (seg_rom psegs))).
  { intros NLR.
    (* li a3,4 ; bltu (strategy) *)
    zstep. zstep.
    destruct (Z_lt_le_dec 4 strategy) as [S4|S4]; [|destruct (Z_lt_le_dec strategy 0) as [S0|S0]].
    { ubt B0. try clear B0. apply KBAD. lia. }
    { ubt B0. try clear B0. apply KBAD. lia. }
    ubf B0. try clear B0.
    (* li a3,9 ; bltu (level) *)
    zstep. zstep.
    destruct (Z_lt_le_dec 9 nl) as [L9|L9]; [|destruct (Z_lt_le_dec nl 0) as [L0|L0]].
    { ubt B1. try clear B1. apply KBAD. lia. }
    { ubt B1. try clear B1. apply KBAD. lia. }
    ubf B1. try clear B1.
    (* the flush test's tail at + 0xd0: lw last_flush ; li -2 ; bne *)
    assert (TD0 : (strategy <> st0 \/ DeflateParams.cfg_func lv0 <> DeflateParams.cfg_func nl) -> forall a0' a3' a4' : word,
      evt psegs Q
        (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                 a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0xd0))) fc None m (seg_rom psegs))).
    { intros DIF a0' a3' a4'.
      zstep. rewrite (sx32_small lf0) by lia. zstep. zstep.
      destruct (Z.eq_dec lf0 (-2)) as [E2|N2].
      - ubf B4. try clear B4. apply KSW; [lia | lia | right; exact E2].
      - ubt B4. try clear B4.
        (* mv s2,a1 ; li a1,5 ; mv a0,s1 ; mv s3,a2 ; jal deflate *)
        do 5 zstep. apply KCALL; [lia | lia | exact DIF | exact N2]. }
    (* lw strategy ; bne *)
    zstep. rewrite (sx32_small st0) by lia. zstep.
    destruct (Z.eq_dec strategy st0) as [ES|NS].
    2: { ubt B2. try clear B2. apply TD0. left; exact NS. }
    ubf B2. try clear B2.
    (* lw level ; auipc ; slli ; addi ; add ; slli ; add ; the two rows' function pointers ; beq *)
    pose proof (cfg_fptr_cellP m lv0 CTAB LVR) as CF0. pose proof (cfg_fptr_cellP m nl CTAB ltac:(lia)) as CF1.
    pose proof (cfg_fptrP_range lv0) as FR0. pose proof (cfg_fptrP_range nl) as FR1.
    zstep. rewrite (sx32_small lv0) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite ?Z.shiftl_mul_pow2 in * by lia. change (2 ^ 4) with 16 in *.
    zstep. zstep. zstep.
    destruct (Z.eq_dec (DeflateParams.cfg_func lv0) (DeflateParams.cfg_func nl)) as [EF|NF].
    - pose proof (proj2 (cfg_fptrP_eq lv0 nl) EF) as EP. rewrite EP in *.
      ubt B3. try clear B3. apply KSW; [lia | lia | left; split; [exact ES | exact EF]].
    - assert (NP : cfg_fptrP lv0 <> cfg_fptrP nl) by (intros E; apply NF; apply (proj1 (cfg_fptrP_eq lv0 nl) E)).
      ubf B3. try clear B3. apply TD0. right; exact NF. }
  destruct (Z.eq_dec level (-1)) as [EL|NL].
  - subst level. cbn in Enl. subst nl.
    zstep. zstep. ubf B0. try clear B0. zstep. apply REST. lia.
  - rewrite (proj2 (Z.eqb_neq _ _) NL) in Enl. subst nl.
    zstep. zstep. ubt B0. try clear B0. apply REST. lia.
Qed.

(* ===================================================================== *)
(** ** + 0x140: back from deflate(strm, Z_BLOCK) *)

(** [rc] is deflate's return; [ai] the stream's avail_in, [bs] / [ss] / [la] the new state's block_start, strstart,
    lookahead. The plain build compares `strstart - block_start` with `-lookahead` in 64 bits (no trap): equal iff the
    sum is 0, as 0 <= ss - bs + la < 2^64. Exits: rc = Z_STREAM_ERROR or Z_BUF_ERROR (+ 0x44), else + 0xdc with
    a1 / a2 = s2 / s3 (level / strategy). Nothing is written. *)
Lemma dpp_post : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s pv nl strategy rc ai bs ss la : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < s -> s + 2^13 <= 2^64 ->
  -2^31 <= rc < 2^31 -> 0 <= nl <= 9 -> -2^31 <= strategy < 2^31 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)] -> 0 <= ai < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__block_start) [C8 (Z_to_bv 64 bs)] -> -2^63 <= bs < 2^63 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 ss)] -> 0 <= ss < 2^32 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 la)] -> 0 <= la < 2^32 ->
  bs <= ss ->
  (rc = -2 -> forall a3' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2 a3' a4 a5 a6 a7
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x44))) fc None m (seg_rom psegs))) ->
  (rc <> -2 -> (ai <> 0 \/ ss - bs + la <> 0) -> forall a1' a2' a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-5)) a1' a2' a3' a4' a5' a6 a7
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x44))) fc None m (seg_rom psegs))) ->
  (rc <> -2 -> ai = 0 -> ss - bs + la = 0 -> forall a0' a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0xdc))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x140))) fc None m (seg_rom psegs)).
Proof.
  intros until la. intros PVR PVH SR SH RCR NLR STR CAI AIR CBS BSR CSS SSR CLA LAR BSS K2 K5 KSW.
  (* mv a3,a0 ; li a0,-2 ; beq *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec rc (-2)) as [E2|N2].
  { ubt B0. try clear B0. apply K2. exact E2. }
  ubf B0. try clear B0.
  (* lw avail_in ; li a0,-5 ; bnez *)
  zstep. rewrite (sx32_small ai) by lia. zstep. zstep.
  destruct (Z.eq_dec ai 0) as [A0|AN].
  2: { ubt B1. try clear B1. apply K5; [exact N2 | left; exact AN]. }
  ubf B1. try clear B1.
  (* mv a1,s2 ; mv a2,s3 ; ld block_start ; lwu strstart ; lwu lookahead ; sub ; neg ; bne *)
  zstep. zstep. zstep. zstep. rewrite ?(zx32_smallP ss) by lia. zstep. rewrite ?(zx32_smallP la) by lia.
  zstep. zstep. zstep.
  destruct (Z.eq_dec (ss - bs + la) 0) as [S0|SN].
  2: { br_t_by B2 ltac:(change 18446744073709551615 with (Z.ones 64) in B2; rewrite !Z.land_ones in B2 by lia;
                         clear - B2 SN BSR BSS SSR LAR; Z.div_mod_to_equations; lia).
       try clear B2. apply K5; [exact N2 | right; exact SN]. }
  br_f_by B2 ltac:(apply B2; change 18446744073709551615 with (Z.ones 64); rewrite !Z.land_ones by lia;
                   clear - S0 BSR BSS SSR LAR; Z.div_mod_to_equations; lia).
  try clear B2.
  (* j + 0xdc *)
  zstep. apply KSW; assumption.
Qed.

(* ===================================================================== *)
(** ** + 0xdc: the level switch *)

(** [lv] is the state's level (the plain build reads it here), [mt] its matches. Equal levels: + 0x1e0 (the strategy
    alone). Otherwise, from level 0 with matches, slide_hash (matches 1, ra = + 0x114) or CLEAR_HASH's
    head[hash_size - 1] = 0 and memset of the rest (matches 2, ra = + 0x1a0); else straight to the row at + 0x1ac. On
    the hash paths s1 is &s->matches and s2 / s3 the level / strategy.
    zlib 1.4 (                 , read in the 1.4 plain ELF at deflateGetDictionary+0x90 / deflateGetDictionary+0x94): the memset returns to + 0x1a0,
    where CLEAR_HASH's `s->slid = 0` is stored (dpp_slid1a0) before + 0x1a4 (the offset map had written + 0x1a4);
    slide_hash still returns to + 0x114, a jump to + 0x1a4. *)
Lemma dpp_sw : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s lv nl strategy mt hs ph : Z) (jlast : word),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__level) [C4 (Z_to_bv 64 lv)] -> 0 <= lv <= 9 -> 0 <= nl <= 9 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__matches) [C4 (Z_to_bv 64 mt)] -> 0 <= mt <= 2 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^64 ->
  (lv = 0 -> mt = 2 -> rw_cells psegs m (ph + 2 * (hs - 1)) [C2 jlast]) ->
  (lv = nl -> forall a0' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1 a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1e4))) fc None m (seg_rom psegs))) ->
  (lv <> nl -> (lv <> 0 \/ mt = 0) -> forall (a0' s1' : word),
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1b0))) fc None m (seg_rom psegs))) ->
  (lv <> nl -> lv = 0 -> mt = 1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x114))) sp gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + AddrP.o_deflate_state__matches)) (Z_to_bv 64 s) (Z_to_bv 64 1) (Z_to_bv 64 strategy)
                a3 a4 a5 a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_slide_hash) fc None m (seg_rom psegs))) ->
  (lv <> nl -> lv = 0 -> mt = 2 -> forall (m1 : mem),
     mem_inv psegs m1 -> munch [(ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1a0))) sp gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + AddrP.o_deflate_state__matches)) (Z_to_bv 64 ph) (Z_to_bv 64 0)
                (Z_to_bv 64 (2 * (hs - 1))) a3 a4 a5 a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_memset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1 a0 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0xdc))) fc None m (seg_rom psegs)).
Proof.
  intros until jlast. intros MI SR SH S8 CLV LVR NLR CMT MTR CHS HSR CHD PH0 PH2 PHH CLAST KSAME K1AC KSL KMS.
  (* lw level ; beq ; bnez *)
  zstep. rewrite (sx32_small lv) by lia. zstep.
  destruct (Z.eq_dec lv nl) as [E|LNE].
  { ubt B0. try clear B0. apply KSAME. exact E. }
  ubf B0. try clear B0.
  zstep. destruct (Z.eq_dec lv 0) as [L0|LN].
  2: { ubt B1. try clear B1. apply K1AC; [exact LNE | left; exact LN]. }
  ubf B1. try clear B1.
  (* lui ; addiw ; add (s1 = &s->matches) ; lw matches ; beqz *)
  zstep. zstep. zstep. zstep. rewrite (sx32_small mt) by lia. zstep.
  destruct (Z.eq_dec mt 0) as [M0|MN].
  { ubt B2. try clear B2. apply K1AC; [exact LNE | right; exact M0]. }
  ubf B2. try clear B2.
  (* mv s2,a1 ; mv s3,a2 ; li a1,1 ; bne *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec mt 1) as [M1|M2].
  - (* slide_hash: mv a0,s0 ; jal *)
    ubf B3. try clear B3. zstep. zstep. apply KSL; assumption.
  - (* CLEAR_HASH: lw hash_size ; ld head ; addi ; slli ; srli ; add ; sh zero ; li a1,0 ; jal memset *)
    assert (MT2 : mt = 2) by lia. pose proof (CLAST L0 MT2) as CL.
    pose proof (munch_refl [(ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    ubt B3. try clear B3.
    zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep. rewrite (lsl32_srl31 hs) in * by lia.
    zstep. remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
    zstep. zstep. zstep.
    subst ha. eapply KMS; eassumption.
Qed.

(** + 0x114 (back from slide_hash): j + 0x1a0 *)
Lemma dpp_j114 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1a4))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x114))) fc None m (seg_rom psegs)).
Proof. intros until t6. intros K. zstep. exact K. Qed.

(** + 0x1a0 (zlib 1.4; back from CLEAR_HASH's memset): slid := 0 (`sw zero,32(s1)`, the 4 bytes at s + 5960), on to
    + 0x1a4 *)
Lemma dpp_slid1a0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s : Z) (jsl : list byte),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  (forall (m1 : mem), mem_inv psegs m1 -> munch [(s + 5960, s + 5964)] m m1 ->
     wmono psegs m m1 -> rw_cells psegs m1 (s + 5960) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrP.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1a4))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrP.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1a0))) fc None m (seg_rom psegs)).
Proof.
  intros until jsl. intros MI SR SH CSL K.
  pose proof (munch_refl [(s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* sw zero,32(s1) *)
  zstep. eapply K; eassumption.
Qed.

(** + 0x1a4: matches := 0, then level / strategy back from s2 / s3, on to + 0x1b0 *)
Lemma dpp_fin1a0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s nl strategy : Z) (jmt : word),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  rw_cells psegs m (s + AddrP.o_deflate_state__matches) [C4 jmt] ->
  (forall (m1 : mem), mem_inv psegs m1 -> munch [(s + 5928, s + 5932)] m m1 ->
     wmono psegs m m1 -> rw_cells psegs m1 (s + AddrP.o_deflate_state__matches) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrP.o_deflate_state__matches)) a0 (Z_to_bv 64 nl)
                (Z_to_bv 64 strategy) a3 a4 a5 a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1b0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrP.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1a4))) fc None m (seg_rom psegs)).
Proof.
  intros until jmt. intros MI SR SH CMT K.
  pose proof (munch_refl [(s + 5928, s + 5932)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* sw zero ; mv a2,s3 ; mv a1,s2 *)
  zstep. zstep. zstep. eapply K; eassumption.
Qed.

(** the return through the epilogue with Z_OK: the post of the paths that store the row (dpp_set) or only the strategy
    (dpp_same) *)
Definition dpp_ok_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo : Z) (W : list (Z * Z)) (m : mem) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ P m'.

(** + 0x1e0 (the level unchanged): li a0,0 ; strategy stored ; the epilogue *)
Lemma dpp_same : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7
     ra' s1' s2' s3' : word) (lo s strategy : Z) (j : list byte) (jst : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  rw_cells psegs m (s + AddrP.o_deflate_state__strategy) [C4 jst] ->
  evt psegs (dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               [(s + 200, s + 204)] m
               (fun m' => rw_cells psegs m' (s + AddrP.o_deflate_state__strategy) [C4 (Z_to_bv 64 strategy)]))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 a1 (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1e4))) fc None m (seg_rom psegs)).
Proof.
  intros until jst. intros MI ST LOSP FR SR SH SS CST.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 200, s + 204)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* li a0,0 ; sw strategy ; j ; the epilogue *)
  zstep. zstep. zstep. do 7 zstep.
  apply evt_done. unfold dpp_ok_post. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|]. eassumption.
Qed.

(** + 0x1ac: the row's four fields, the level and the strategy stored; the epilogue *)
Lemma dpp_set : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7
     ra' s1' s2' s3' : word) (lo s nl strategy : Z) (j : list byte) (jmc jml jlv jst jgd jnc : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) -> 0 <= nl <= 9 ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytesP] ->
  (s + 5968 <= AddrP.d_configuration_table \/ AddrP.d_configuration_table + 160 <= s) ->
  rw_cells psegs m (s + AddrP.o_deflate_state__max_chain_length) [C4 jmc] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__max_lazy_match) [C4 jml] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__level) [C4 jlv] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__strategy) [C4 jst] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__good_match) [C4 jgd] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__nice_match) [C4 jnc] ->
  evt psegs (dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               [(s + 188, s + 212)] m
               (fun m' => rw_cells psegs m' (s + AddrP.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain nl))]
                          /\ rw_cells psegs m' (s + AddrP.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy nl))]
                          /\ rw_cells psegs m' (s + AddrP.o_deflate_state__level) [C4 (Z_to_bv 64 nl)]
                          /\ rw_cells psegs m' (s + AddrP.o_deflate_state__strategy) [C4 (Z_to_bv 64 strategy)]
                          /\ rw_cells psegs m' (s + AddrP.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good nl))]
                          /\ rw_cells psegs m' (s + AddrP.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice nl))]))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1b0))) fc None m (seg_rom psegs)).
Proof.
  intros until jnc. intros MI ST LOSP FR SR SH SS NLR CTAB STB HMC HML HLV HST HGD HNC.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 188, s + 212)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (cfg_row_cellP m nl CTAB NLR) as ROW.
  (* slli ; auipc ; addi ; add ; four lhu ; five sw *)
  zstep. rewrite ?Z.shiftl_mul_pow2 in * by lia. change (2 ^ 4) with 16 in *.
  zstep. zstep. zstep. remember (AddrP.d_configuration_table + nl * 16) as rb eqn:Erb in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. subst rb.
  (* li a0,0 ; sw strategy ; j ; the epilogue *)
  zstep. zstep. zstep. do 7 zstep.
  apply evt_done. unfold dpp_ok_post. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  pose proof (cfg_row_range nl NLR) as (RG1 & RG2 & RG3 & RG4). rewrite !zx16_smallP in * by lia.
  repeat (split; [eassumption|]). eassumption.
Qed.

(* ===================================================================== *)
(** ** slide_hash(s) on P, the callee of the level switch: head[] then prev[] slid down by w_size, each by a branchless
    do-while loop over a pointer from the last entry down to the first (no UBSan checks) *)

(** a u16 store the walk made, as an E1 cell (ZdParamsRawU.rw_C2_cell) *)
Lemma rw_C2_cellP : forall (m : mem) a v, rw_cells psegs m a [C2 (Z_to_bv 64 v)] -> MemRel.cell psegs m a 2 v.
Proof.
  intros m a v ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (bytes_at_rdn psegs m a _ 0 2 B ltac:(rewrite length_le2; lia)) as R.
  rewrite Z.add_0_r in R. unfold wa in R. unfold MemRel.cell, SymEx2Expr.zw.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CkP.BridgeKit.rdn_conv. rewrite R. rewrite CellBridge.le2_Z_to_bv. reflexivity.
Qed.

(** an E1 u16 cell inside a writable range, as the walk's rw_cells (ZdParamsRawU.cell_rw_C2_inP) *)
Lemma cell_rw_C2_inPP : forall (m : mem) a v A n, MemRel.cell psegs m a 2 v -> wr_at psegs m A n ->
  A <= a -> a + 2 <= A + n -> 0 <= a -> rw_cells psegs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C2 psegs m a v C); lia|].
  cbn [cells_size csize]. apply (wr_at_sub m A n); first [exact W | lia].
Qed.

(** one step of the loop's array: entry n - 1 becomes slid *)
Lemma slide_cells_stepP : forall (m m' : mem) P hs n ws (f : Z -> Z),
  MemRel.cells psegs m P 2 2 hs (fun i => if i <? n then f i else slid ws (f i)) ->
  munch [(P + 2 * (n - 1), P + 2 * (n - 1) + 2)] m m' -> 1 <= n <= hs -> 0 <= P -> P + 2 * hs <= 2^64 ->
  MemRel.cell psegs m' (P + 2 * (n - 1)) 2 (slid ws (f (n - 1))) ->
  MemRel.cells psegs m' P 2 2 hs (fun i => if i <? n - 1 then f i else slid ws (f i)).
Proof.
  intros m m' P hs n ws f C MU Hn HP HPH C1 i Hi.
  destruct (Z.eq_dec i (n - 1)) as [->|Ni].
  - rewrite (proj2 (Z.ltb_ge (n - 1) (n - 1)) ltac:(lia)). exact C1.
  - replace (if i <? n - 1 then f i else slid ws (f i)) with (if i <? n then f i else slid ws (f i))
      by (destruct (Z.ltb_spec i n), (Z.ltb_spec i (n - 1)); first [reflexivity | lia]).
    eapply cell_munch; [apply (C i Hi) | exact MU | lia | cbn; lia | cbn [disjoint_from]; split; [lia | exact I]].
Qed.

Lemma slide_cells_allP : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegs m P 2 2 hs (fun i => if i <? 0 then f i else slid ws (f i)) ->
  MemRel.cells psegs m P 2 2 hs (fun i => slid ws (f i)).
Proof.
  intros m P hs ws f C i Hi. specialize (C i Hi). cbv beta in C. rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)) in C. exact C.
Qed.

Lemma slide_cells_noneP : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegs m P 2 2 hs f -> MemRel.cells psegs m P 2 2 hs (fun i => if i <? hs then f i else slid ws (f i)).
Proof.
  intros m P hs ws f C i Hi. cbv beta. rewrite (proj2 (Z.ltb_lt i hs) ltac:(lia)). exact (C i Hi).
Qed.

(** an array of u16 E1 cells outside the stores' intervals is unchanged *)
Lemma cells2_munchP : forall W (m m' : mem) P n (f : Z -> Z), MemRel.cells psegs m P 2 2 n f -> munch W m m' ->
  0 <= P -> P + 2 * n <= 2^64 -> (forall i, 0 <= i < n -> disjoint_from W (P + 2 * i) 2) -> MemRel.cells psegs m' P 2 2 n f.
Proof.
  intros W m m' P n f C MU HP HPn D i Hi.
  eapply cell_munch; [apply C; exact Hi | exact MU | lia | cbn; lia | exact (D i Hi)].
Qed.

(** + 0x30: the head loop, entries 0 .. n - 1 still to slide (a2 = &head[n - 1], a3 = head - 2 the end) *)
Lemma shp_loop1 : forall (K : nat) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph n : Z) (fh : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= hs -> hs <= 65536 -> 1 <= ws <= 32768 -> 0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^47 ->
  (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) ->
  mem_inv psegs m -> munch [(ph, ph + 2 * hs)] m0 m -> wmono psegs m0 m -> wr_at psegs m0 ph (2 * hs) ->
  MemRel.cells psegs m ph 2 2 hs (fun i => if i <? n then fh i else slid ws (fh i)) ->
  (forall (m1 : mem) (a2' a4' a5' : word),
     mem_inv psegs m1 -> munch [(ph, ph + 2 * hs)] m0 m1 -> wmono psegs m0 m1 ->
     MemRel.cells psegs m1 ph 2 2 hs (fun i => slid ws (fh i)) ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) a2' (Z_to_bv 64 (ph - 2)) a4' a5' a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_slide_hash + 0x50))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) (Z_to_bv 64 (ph + 2 * (n - 1))) (Z_to_bv 64 (ph - 2))
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_slide_hash + 0x30))) fc None m (seg_rom psegs)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros Q m0 m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph n fh
    HK HN HSR WSR PH0 PH2 PHH FR MI MU WM WR C KX.
  assert (PHE : 2 <= ph) by (clear - PH0 PH2; Z.div_mod_to_equations; lia).
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegs m (ph + 2 * (n - 1)) [C2 (Z_to_bv 64 (fh (n - 1)))]).
  { eapply cell_rw_C2_inPP; [| exact (wr_at_transport psegs m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  remember (ph + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
  (* lhu ; subw ; sltu ; addi ; and *)
  zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_smallP (fh (n - 1))) in * by lia. rewrite (unsigned_lit (fh (n - 1))) in * by lia.
  rewrite (slide_word (fh (n - 1)) ws) in * by lia.
  (* sh ; addi -2 ; bne *)
  zstep. zstep. zstep. name_mem m2.
  pose proof (slid_range ws (fh (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegs m2 ph 2 2 hs (fun i => if i <? n - 1 then fh i else slid ws (fh i))).
  { subst pa. eapply slide_cells_stepP; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cellP; eassumption]. }
  destruct (Z.eq_dec n 1) as [E1|N1].
  - br_f_by B2 ltac:(rewrite ?land_pos64 in B2 by lia; lia). try clear B2.
    replace (pa + -2) with (ph - 2) by lia.
    eapply KX; [eassumption | eassumption | eassumption |].
    apply slide_cells_allP. replace 0 with (n - 1) by lia. exact C'.
  - br_t_by B2 ltac:(rewrite ?land_pos64 in B2 by lia; lia). try clear B2.
    replace (pa + -2) with (ph + 2 * (n - 1 - 1)) by lia.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) Q m0 m2 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 s ws hs ph (n - 1) fh); first [reflexivity | lia | eassumption].
Qed.

(** + 0x78: the prev loop, entries 0 .. n - 1 still to slide. zlib 1.4 (                 , read in the 1.4 plain ELF
    at deflate+0xa80 .. deflate+0xa9c): a0 keeps the state for the store of slid after the loop, so the loop runs as the head
    loop does, on a2 = &prev[n - 1], a3 = prev - 2 the end, a4 / a5 (1.3.1: a0, a2, a3 / a4), and leaves at + 0x98
    (the offset map had written + 0xa8, the ret) *)
Lemma shp_loop2 : forall (K : nat) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws pp n : Z) (fp : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= ws -> 1 <= ws <= 32768 -> 0 < pp -> pp mod 2 = 0 -> pp + 2 * ws <= 2^47 ->
  (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) ->
  mem_inv psegs m -> munch [(pp, pp + 2 * ws)] m0 m -> wmono psegs m0 m -> wr_at psegs m0 pp (2 * ws) ->
  MemRel.cells psegs m pp 2 2 ws (fun i => if i <? n then fp i else slid ws (fp i)) ->
  (forall (m1 : mem) (a2' a4' a5' : word),
     mem_inv psegs m1 -> munch [(pp, pp + 2 * ws)] m0 m1 -> wmono psegs m0 m1 ->
     MemRel.cells psegs m1 pp 2 2 ws (fun i => slid ws (fp i)) ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) a2' (Z_to_bv 64 (pp - 2)) a4' a5' a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_slide_hash + 0x98))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) (Z_to_bv 64 (pp + 2 * (n - 1))) (Z_to_bv 64 (pp - 2))
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_slide_hash + 0x78))) fc None m (seg_rom psegs)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros Q m0 m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws pp n fp
    HK HN WSR PP0 PP2 PPH FR MI MU WM WR C KX.
  assert (PPE : 2 <= pp) by (clear - PP0 PP2; Z.div_mod_to_equations; lia).
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegs m (pp + 2 * (n - 1)) [C2 (Z_to_bv 64 (fp (n - 1)))]).
  { eapply cell_rw_C2_inPP; [| exact (wr_at_transport psegs m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  remember (pp + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
  (* lhu ; subw ; sltu ; addi ; and *)
  zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_smallP (fp (n - 1))) in * by lia. rewrite (unsigned_lit (fp (n - 1))) in * by lia.
  rewrite (slide_word (fp (n - 1)) ws) in * by lia.
  (* sh ; addi -2 ; bne *)
  zstep. zstep. zstep. name_mem m2.
  pose proof (slid_range ws (fp (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegs m2 pp 2 2 ws (fun i => if i <? n - 1 then fp i else slid ws (fp i))).
  { subst pa. eapply slide_cells_stepP; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cellP; eassumption]. }
  destruct (Z.eq_dec n 1) as [E1|N1].
  - br_f_by B2 ltac:(rewrite ?land_pos64 in B2 by lia; lia). try clear B2.
    eapply KX; [eassumption | eassumption | eassumption |].
    apply slide_cells_allP. replace 0 with (n - 1) by lia. exact C'.
  - br_t_by B2 ltac:(rewrite ?land_pos64 in B2 by lia; lia). try clear B2.
    replace (pa + -2) with (pp + 2 * (n - 1 - 1)) by lia.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) Q m0 m2 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 s ws pp (n - 1) fp); first [reflexivity | lia | eassumption].
Qed.

(** slide_hash's contract on P: back at ra with a0 .. a7 clobbered, head[] and prev[] slid, nothing else written.
    zlib 1.4 (                 , read in the 1.4 plain ELF at deflate+0xaa0 .. deflate+0xaac): slide_hash ends with
    `s->slid = 1`, a 4-byte store at s + 5960 (`lui ; add ; li a1,1 ; sw a1,1864(a0)`); the contract takes those 4
    bytes and returns the cell *)
Definition slide_postP (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph pp : Z) (fh fp : Z -> Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (a0' a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (s + 5960, s + 5964)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ MemRel.cells psegs m' ph 2 2 hs (fun i => slid ws (fh i))
    /\ MemRel.cells psegs m' pp 2 2 ws (fun i => slid ws (fp i))
    /\ rw_cells psegs m' (s + 5960) [C4 (Z_to_bv 64 1)].

Lemma slide_hashP_spec : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph pp : Z) (fh fp : Z -> Z) (jsl : list byte),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] -> 1 <= ws <= 32768 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs <= 65536 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__prev) [C8 (Z_to_bv 64 pp)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^47 -> 0 < pp -> pp mod 2 = 0 -> pp + 2 * ws <= 2^47 ->
  (ph + 2 * hs <= pp \/ pp + 2 * ws <= ph) -> (s + 5968 <= ph \/ ph + 2 * hs <= s) ->
  (s + 5968 <= pp \/ pp + 2 * ws <= s) ->
  MemRel.cells psegs m ph 2 2 hs fh -> (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) -> wr_at psegs m ph (2 * hs) ->
  MemRel.cells psegs m pp 2 2 ws fp -> (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) -> wr_at psegs m pp (2 * ws) ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  bv_unsigned ra mod 2 = 0 ->
  evt psegs (slide_postP F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph pp fh fp m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_slide_hash) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsRawP ()) [] "#2N$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=g01:bQ!t=$5gS1>!t4$!t+&?O1S1@Q1:O2!sh'!t0$AO1S1BQ1:!s%zg002]S1CQ!s%4!u,%!s2/g00E1S1DQ1<O1S1Eg01;NS1Fg004AS1GfXO2g00R3S1Hg00@<S1If8!s:$?`S1Jg00@ZS1Kf9g01<RS1Lg005IS1M!v$/NQ1MQ!v;&>!s<+OO1S1PO1S1QO2S1RO2Q1LQ!sS&!wM$SO2S1T!t<$JES1UQ1Cg01<oS1Vf:!sM$!x'$WO2Q1IO3g003;S1XQ1Gf\Q1Kf;Q!tV&!s%+!wZ$YO1S1Z!tS%[O1S1\!t1$6LS1]g006lS1^g01=OS1_g00BYS1`Q19f:O2O1g00;OS1aQ1^O1O3O4g00;oS1bQ1J!t=$3O1f;O2S1cQ1J!tQ6!s%28!tV%dO1S1eO1!s4%f!s/'gO1S1hO2O2Q!uN%^Q1Kf=!s{->Q16!sT'iO1S1jO2Q1]Q1^Q1_Q!u/%;O2O1Q!u&-Q!t}1<O2Q1Jf<!s}'g!su%k!tF-`Q1Kf?!uC1>!s%'!x?&lO1S1m!t['nO1S1o!t['g00ATS1p!t`&<!t`1S1qO4!t8&aQ1Kf@!vU4!t'$r!t''sO1S1tO2Q!s_%HQ1If>O2Q!y:$Q1Vf?Q1N!y,&!u`$Kf@g00A7S1uQ1NfA!uQ%!z,+!uA+!y7$vO1S1wO1S1xO1S1yO2S1zO2!t6&@!t6/A!t64BQ!t1%EO2S1{O2Q1z!yu$QYS1|!sJ&DQ1{O2fC!w>$Q1KfC!s[&FO2S1}O2fD!to%!sW'H!v-4>!s+-w!v5'~!s/%!s5&20O2fE!t2+EQ!t$$H!t$1IQ!sM5!tY$!sN$fIO2O2g01>TS21Q1GfkfGQ1Ng0096S22Q22g009US2!xr%24fHfEO7!v<$!yz%If0O2S25Q1Hf0fJ!tL%!sA'Hf1O1!vx$!s1%!wY-6O1S26O2S27O2O2!#4^$i201ipB1120g01?XS28Q1GfmfI!u+&JO2O4Q!ty%nfIQ1NQ24fLfG!tb+!tX'N!tX1J!tX,!s1$Q!tE/!t@%Q!t;%pfK!t;&NO2O4g01@ZS29Q1GfqQ1KfP!|442Q!w`%S2:!wc,;O!|%,81S2<Q!vm$Q24O1S2=O1S2>fIO2!}n1!z6&g00m8S2?Q19f!|r$!zC'g00H<S2@Q1:g01A`S2A!}%&RO2S2Bg01BhS2CQ11!tf$OO1S2DO1S2Eg00ihS2FQ2EQ1jg00jKS2G!s4%O2O3S2HO2S2IO2S2JQ1:!t[$;Q1:O1S2K!s1$EQ2Kg01CPS2LQ1Gftf0Q2>!vB$DUS2M!td%E7S2NQ1AQ19g01EbS2O!s1%FKS2PQ1Ag01FiS2Qf0O1O4O3S2!u3$Sg00cTS2T!tB&Ui211xi222bsn10112100021112200Q!t='GiS2V!u{&QO2S2WO1S2XO2S2YO3i231bpB0123S2ZQ!vX$!sS%Q1KfRQ2!{h$Q!sA&;Q1EO1S2[!t+$Eg01HjS2\!#6i+PO2S2]O1S2^!ye$2[Q1UQ!v=-f0Q2SQ2U!u#5S2_Q!t`%41o!t`$4!t]&2VQ!sz%`!w=&2K!uT%!|i%a!s]$!u:%g00MeS2b!sI+Q2`O2S2cO2Q!w;'Q!w6$Q!w1$Q2Qg01IoS2d!t2$!w7%g01JoS2e!s9%6Q!x<%s!v6/1jO2S2fO2S2g!xR'L<S2h!sP%2f!#9{%2^!#85,2iQ23Q2^Q2>Q2gfDQ2b!v7$^O1!t|$^Q2^O2S2j!#6a%!sA%g01MJS2kQ!se$O2Q2jO3eQ2bg00OkS2lQ2>O2S2m!v9$lQ2>g01NPS2nQ!wL$3eg01OTS2o!y#%P0S2pQ1KQ2fg00J_S2qQ23O1O2S2rO1Q2gg01PoS2!u=$2rg01R:S2tQ1C!s7$fQ2r!u0$CQ2fO2Q2o!s1$r!s@$!s2$!v@%KQ1jQ!t&+O2!sq&XS2u!v_$!sB+3O4O4O6!s-$<O6!w,+Q!~?$Q2BO2!zF&S2vg01S;S2w!zZ'6!yw2!ws+2v!w^$!z,;Q2cO3e!sc<J!scFg01TMS2x!ts%g01U2S2yQ2E!s7$HO3S2zO3S2{g01U]S2|Q2BQ2E!sA$!u-'g01VhS2}!tE&{Q2>!tY$R!{6$2S2~O5S3!t|1!s5$Q2Ke!zh$X6S31Q1Gg01YCS32fsfrfqfpfofnfmflfkfjfifaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMftOQg01Z[S33!sn5!~F&SO2S34fhfgfffefdfcfb!t1?OO!|M,!#CB->!#8u0!s;/>Q1mO1S35!#9$%36O1S37!s2%8O1S39!#>,-O2S3:frQ2Uftg01[]S3;Q1GO1Q2F!~V$M!t?1!s%2>!tQ:!s++i!t9,S3<!tH0!s9$=!s95>Q2GQ1AQ3>O2O3S3?g01\fS3@g01]RS3Ag01^>S3B!tq$@Q1MQ2DO1S3C!s_$!s7$!s~$!sd$D!sL,1YO1S3E!sL-<!sL%Q2HO5S3F!sK$4O1S3Gg01^^S3Hg01_`S3IQ1:Q!s+@g01`M!#9Y$3J!#6f%TO2S3KQ3JO4!s8&dO2S3L!s8/kO2S3M!sp'!s`'\O2S3N!sN$S3O!sS+oO2S3P!tK1!sY'`O2!sV&Q!s8&hO2S3R!sN3XO2S3S!sQ&TO4S3U!t-+qO2S3V!uY7!sd'b!t4+W!s8&iO2S3X!sN3ZO2S3Y!sQ&Z!t/+mO2S3[!t%9^O2S3\!sY&]!s;&fO2S3^!sQ3VO2S3_!sQ&`O4S3aO4O4Q2U!wk=!sb'c!u8+b!s8&jO2S3c!sN3[O2S3d!sQ&eO4S3f!s@&nO2S3g!t+9_!t++hQ2Y!sD3WO2S3i!sG&j!u%%!s?$pO2S3k!u,?a!t#+l!s8%Q34O2!sL3YO2S3m!sO&nO4S3o!s@&lO2S3p!t&9]O2S3q!s\&r!s;&eO2S3s!sQ3UO2S3t!sQ&uO4!s$%!#4T5!~r'39O1S3vO1S3w!~D+2S3x!#3{%Q!#3v%O7S3y!#=p&BO1S3z!tA$BQ3?O2S3{!#=s$3zg01a:S3|Q1GQ3:O2Q3{O3d!#=n$eJS3}Q3BO2S3~!sU$}g01b<S40Q3?O1Q3B!sR%Q1;g01c<S41g01c\S42Q1CO2S43O1S4!w]$43g01dHS45Q!sD$Q3FQ3GO4O2S46!t\%44g01dhS47!t,%46O3dg01eYS48!to$!uS%ftQ!#;6$34Q2zO3Q2>Q2~Q2X!#3?$fjS49Q!tY$h2S4:Q1=O2S4;Q45Q!s4$g01h[S4<g01iDS4=Q1@!w\$Df0!{W=!s+%uQ3s!#3v$3pQ3rO4Q!y~,lQ3XQ3nO4O4S4>!xP&rO2S4?!sI'fQ!{P,h!sH&gO2S4@Q3jO4S4A!sd%B!}2B!#5K%S4CQ3MQ3OO4S4DQ3PQ3UO4S4EQ!#3}2!#3e%!#<#%TO2S4FO2Q3ZO4S4GQ3[Q3aO4S4H!z@$5!w$,!#HV&3GO2S4IO3fsQ2UO5fuO4O2pB0121Q49g01j4S4JQ3yO2S4Kf0g01k;S4LQ4KO1O;!#Gl&W!wj%lDS4M!xA$2ft!#>k7b!#>kKuOQS4NQ3H!uc&!v\5!v:&!s8%QQ2aQ3TO4O4Q3VQ!ui%ftQ3x!uQ$fu!|R,!#IG&!u3'A!z0$CQ2EQ!#Na%oQ!#N\%oO2O3S4OO2S4PO2S4QQ!#JE'!#C_1uf0!#Pu&!s%%>O1O1S4RO1S4SO1S4T!#4x&!#JD,9Q!#NJ&S4UO2S4V!#DC10!#N0,Q2WO2S4W!u7'S4X!#Ml2SQ4PO2O2Q!sA%!#Md&Q2\Q1p!#LY$4Y!#MU;!tL:S4ZQ!tD+!#MP']!v%,2a!sF,3Q!#M9/]O2S4[O2!uj2g00HZS4\!#M0'g01mES4]!#M-0t!uP/1oO2S4^O2S4_Q!vl%h!sK%4^!#M%%4Y!#M%,4`Q23Q4YQ4TQ4_fC!#M%44YO2S4a!#M%/Q2kQ!s`$O2Q4a!#L|$Q2lQ4!|m$b!#Lw%4TQ2nQ!vi$3eQ2o!ub$pQ1KQ4^!#K_+S4cO1Q4_Q2sQ4^Q4cQ!#LY$4^!s5'b!s5%!#LY'4c!sg$!#LY&SQ1K!zM$!#LY,4cQ2u!v,$!#LTJ34O2S4d!y1&S4eQ2w!y@'!#LR9tQ4e!w&%!zP;4[!#LR;tQ4Q!scG!#8=+!#LH&4OO3S4fO3S4gQ2|!sB$E!s<$!tw+!#L>$tQ4gQ4TQ1EQ4U!#L>%4hO5S4i!th0!s5$!#L>$Q31Q1GQ4N!#3WK!{$%BO2!#3_%S4j!#3b&S4k!#3e8!#J1B>!#I}3>!sA42Q1n!#Ic,4l!#Iv34m!s95n!#J1%4n!#4c$oQ3@g01nJS4pg00ejS4q!#I^&Q!#IV+!sq$!sW$r!sD&!#It-!tJ$2O3Q4OO5S4sQ3G!#79+!vT&>Q!#;Q:4WQ!#CH$!#EM$!vR&!#Nj4!#A+/4t!#7X3S4uQ2bQ!#@|'4!~h$v!#@|&Q!#@w%xO2Q4vO3dQ!#@g&Q40Q4o!#@b-!#@E&Q!#@@'!uK$!#@@$w!#@@&Q47!s^%4wO3dQ!#@60u!zw&4FQ4fO3Q4TQ4h!#;J$Q49Q!#?y,Q4<Q!#?o'4r!#?oD`Q3^!#?o%[Q3]O4S4x!#>4,WQ3cQ3Z!zJ%y!#?P%sO2S4zQ4E!#IRC!#@s%S4{!#@v/oO4S4|!x3-!s+%b!#?C/UO2S4}O2Q3eO4S4~Q3gQ!#@f%50O4O5!v5+3xQ4IO3ft!#?8$v!#?8/Q4JQ4uO2S51f0Q4LQ51!#?--AQ4F!#<y0\!#<y&\!zc$52O2S53O2S54Q!#<y:v!#dJ%!#YY<!~8%VQ4FO1S55O2S56!#<D'57!#<D2TQ53O2O2Q!sA%!#<D/_Q34O1S58!#<D02_Q!sy+!#bK,!sR%9Q!#<%-!tI,!#<%/59O2S5:!#b<<Q2d!sv$!#b7$Q2e!s4%!#<&&u!u6/1\O2S5;O2S5<!v:&h!sK%5;!#<&%58!#<&,5=Q23Q58Q2>Q5<fH!#<&458O2S5>!#<&3!s`$O2Q5>O3eQ!#ap,Q2nQ!vD$!#;w15;!#;w,5?O1Q5<Q2sQ5;Q5?!#;w%5;!s5'b!s5%!#;w'5?!sg$!#;w&TQ1K!yK$!#;w,5?Q2u!uz$!#;wJ4FO2S5@!xd&S5AQ2w!xs'!#;w9uQ5A!z3A5:!#;w;uQ54!scG!#3~'!#;w'5!{{$BO3S5CQ2|!sB$E!s<$!#;w1uQ5C!#Mh$O5S5D!t\0!s5$!#;k/32fu!#I87c!#I8KvOQ!#8u0yQ4zQ4j!#4T$50O4fuQ4tftQ2Ufv!#<,M!#;m-!#_8:[!#;_,5E!#;r35F!s95G!#<,%5G!#3o$HQ3@Q3AQ!#_%-1vO1S5I!#;e+!so$!sU$J!#<'5!tH$2O3Q52O5S5K!#<'5!v:&!#83056!#83%!vP6!#VA5>Q3!tf$L!uE+2S5M!vw2O7S5N!#<3/5HO2S5O!#<314tO2Q5O!#<325H!#<3@!uS$O4O2S5P!#<3-!s^$5P!#<34v!{3'}Q5B!#UC'55Q!#<3@5J!#<3DjQ4@!#<3%gQ3hO4S5Q!#:|,bQ3MQ3eO!#\G+tO2S5RQ4|!#<0D!#=4$S5S!#=7'5TQ3VQ4GO4S5UQ4z!xG1C!#<3/VO2S5VO2!#U2$5W!#U2&O4S5XO4O5!v5,t!#<3$u!#<3$w!#<335NO2S5Y!#<3%Y!#<3,4F!s+$!#T6&v!~$8d!~$LwOQS5Z!zv9!vv22a!#>\$5[O4Q!vo-5XO4fvQ5M!uE$fw!#T9:g01o6S5\Q34Q2?Q11!#|3$5]Q2FQ5]!{\$3O1Q2G!s4-!}5%^O2S5_O2S5!#wo&1:f0!w=%g020>S5afT!sZ,S5bO2S5c!tO0CfSQ1C!sc%!|w&5af0!t8-2S5dQ5cO3i251z!sa$5Q2b!sV0S!sV1eO2Q4dg020^S5ffSg0221S5g!s0$38S5hfRQ1!x<$i!$%g%RO!$+`$I!s>&j!s4'VfT!s9$!$%s,000S5kg023iS5lQ1NQ1QO2S5m!$/y$!sh&n!sh'QO!$0:%Q1R!sl3oQ5jg00GDS5pg024QS5q!sw%f1!vF$000i262Ha!uo$6S5rQ5jQ5p!t''!sx/!sF$sQ5hfXQ1WO2S5t!uT&XO2S5u!sZ'!sA$v!uW,Z!s9$!ti3wQ!uR&yO2S5xQ!uG,y!uG,z!s\3y!tm&!u=&y!u=,!u7'z!u71z!u73{!tF'SO2S5|!tF-S!tF,T!tF3}!tF1S!tF5~!tF1T!tF260Q5h!#?r$f{O2S61!x6%6!y-'61O2Q!y--!sR&}O2S63!y9764Q5hfZ!sm&5!wQ&ZO2S66!so/f\!sd8!$1X$ag00ROS68O1Q1DQ68O1g00XWS69Q1Cf1O2S6:g00YSS6;Q1C!sE$Z1S6<g00ZUS6=!s;'[@S6>g00[_S6?Q6?g00\?S6@g00]CS6AQ!sQ&Q6>Q!sG$Q!sB$^KS6B!sB;oS6CQ1Cg00ajS6D!u$$!~M+6Eg00bmS6Fg00_ZS6G!sF$3O2S6HO4g00bMS6IO7S6JQ!t29Q!t,$Q6HQ6FQ!t-&kO2O4Q!s^%KO7S6LQ2TQ6?O1Q!u;9!t&B!s|%IO2S6M!t5$H!t,+N!teCg0255S6Og025\S6P!sw-!xc$QQ19O3S6R!sy&O7S6SO8g00d6!t#,@O2S6Tg00dXS6Uf0f2Q2bQ3}Q4qO2S6V!#>Q$g00fJf0f2O2Q4qO3dg00g6!u3%f1O3S6WO4S6Xi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!|5$:Q!$:H+!$AD%0O2S6YQ1Jf0!wB$S6!{$$[!$8z+!xZ$\Q1Hf1!|e$O2S6]!|j-:f0f^fQO2S6^i2;7__arith!tM$;i2<7__sat12!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%20!s7$Di2E!s7&1!s7$EO2!#KP&!#9p,Q4d!#9q-Q5e!#IY%!sJ25_!sE45`!s5%g026?S6_g026gS6`Q34Q2NQ5]!sd$^O3S6aO3S6bg027SS6cQ34Q5^!t[-6bQ5eQ1:!#Jj+5Z!#>x;4~!#>g+S6d!#>j>!#J79>!#J:3>!s>42!#I-$6eO1S6f!#Ip36g!s95h!#J'%6hO2O3S6ig028]S6jQ6`!#J,,rO1S6k!#Ig+!sq$2O3!#J&&!$&K,!tG$2O3Q5^O4S6l!#J&/!uq%!v8&!#Ds,!#DP%!vV%!#bo&5c!#bo+6m!s,%nfv!#_=5!#J0/6o!#B\3!#J,/6iO2S6p!#J,15MO2Q6p!#J,26i!#J,@!uV$O4O2S6q!#J,-!s^$6!#37$29IS6r!z[$!#Ii$J!#E;8!s+0TQ3R!#IR%PQ3Q!#M9$5W!#IA'uO2S6sQ5UO4S6t!#IDA!#JE%S6u!#JH'6v!zV'S6wQ5R!sY04{!#ID/WO2S6xO2Q3rO4S6y!#y'/2a!#y'%O4O4fwQ6ofvQ2Ufx!#F{,2i2F1tpB012FQ6_Q6`Q4FQ6aO3Q5cf0O5!|P,!xP$!x14!{{F!#h21!s>8>!s%635O1S6z!{y,{O1S6|O1S6}!s7%!$L@%S70!|N471!s952!|a&72!|a$73g02:SS74g02;?S75!|C6!sn$!|^9!tD$!sA&2E!|p$}O1S76!#af%76!t5%7O4S78!||<!|v&T!#T-/!xS-Q1KfTg00W[S79!#IL+7:!#|U%!z?%!}=%!}:6!w2-38O1S7;O1S7<O1S7!$7;+2S7>!}RA73O2S7?!}R26oO2Q7?!}R373!}RA!v+$!}R$7@!}R/!s^$7@O3dQ!}M;!|`5!|>%!#OW&!s:&!{p2!vl-5afU!#Bt,7AO2S7BO2!$&?&7C!|=&7>!|=6!|8,75!#^D/77O3S7DO3S7EQ7:Q2tQ1:Q7E!#`f+5@Q!x--Q7:g02;kS7F!#^p%77O3!#`s$!sM,6O5!#QN&2=5S7GQ5c!#vJ$7HQ!#Ps2Q1KQ7Af!#?Y$7I!#gs'7J!#gs1Q5bQ4d!sM%KQ!sE7fS!sD%L!sD$b!uA$LO2Q7Kg02><S7MfSQ5b!#<c$!s]'!#c?$5cO2!t++NQ2w!t<+!#=6&7NQ7L!#>7+7H!s5&!vs%!uW%3S7Og02?PS7P!uj'!sg,OQ7L!#=w/32fw!#Ve7e!#VeKx!#ac'!yy;!s8&b!}S3U!ww,S7QO2S7R!#nc%!zQ%7CO4S7S!yk9!#6><!#5o4!#6;7!s>%P!#5>-T!#5M0U!s,%V!s</!s9%W!#5g&W!#4X$Xg02@YS7YQ!#5b'1M!$E?$7Z!#5O,V!#5j/!#?e-!tJ$!sr$[Q!#x72Q!s?%\O4S7]!#bg;!s+0T!w2&7I!$;]%!#<b3!#<X%Q2UQ!w%&!#?k4!#5?0^!~54!#5?0XO2S7_!#5?17>O2Q7_!#5?3X!#5?A]!#5?'`!#5?/XO1Q7`!#5?>!s+<nQ2a!v&&kQ3l!yz%6y!#?f'vO2S7aQ6w!#b%D!#@V$S7b!vu'S7c!#D%+!#ap0Q1KfV!{P/dO2S7e!#b$&7f!wS%!t1/5S!#@;/XO2O2!#c8$7g!#;4;5afV!#7F-!$iV$!#yh%7iO4S7jO4fxQ7^fwQ2Ufy!#7F;7BQ4FO3Q7If0!#6G&Q5\Q7RQ2?Q!#`b/7O1S7k!#`e%7k!zh%lO2S7mO2S7nQ!#6k35aQ7d!sQ$S7oO2S7p!#`W0Q7QQ!#`X6!t'$2S7qQ!sX+!#`N2Q7Q!sM+rO2!#6W%7RO2S7sQ5fQ7QQ5g!s+$h!#_u%!#Q2%T!#Z20fV!#YA5Q5mQ5oQ5rQ!#^[$!#^,$Q66Q!#^C-\!#^C5Q5xQ5yQ5zQ5{Q5|Q5}Q5~Q!#[p$!#[:%S7!#_J%Q63!#[f6p+01@O2!#[$67uQ5h!#[C%S7!tY&f\!uH2^!sa8w!w1$aQ!#[^-Q6:Q!#[J%Q6<!#W^8!#XzaMQ6Fg00`dS7x!#Z7&D!xj$!#=X'3S7y!#X<%!ssA7yQ6OQ!#Xi-7zO8Q6TQ6X!#Wb$!#WV$!#WM$!#WE+!#Vy,Q1Kf1!}Y/{!#aX$7{!#W/&7|!#W/1`fSO!#Vh$;!#Vn$!#Vc$!#VX$!#VM$!#VB$!#V7$!#V+$!#Uy$!#Un$!#Uc>7s!{,&Q7r!#U^57sQ7m!sE47n!s5&!#KT$7R!#UT+7lO3S7}O3S7~Q6cQ7RQ7l!#>V-~Q7r!#>V2x!#>X7f!#>XKyOQS80!#7;E!#6%/Q7hfUO2S81O2S82!#:\'!#7X1!#7N%S83Q2UQ!#5/:!#MzH!#>w1!s82!$y@$84!s,%5!#>J386!s957!#>]%87!{/$88Q!#V|-26!#>5+!sd$!#M<8!t:$2O3Q7lO4S89!#>7/!un%!#:A=!#>=%p!#>=1S8:Q4zQ!#9k&7iO4O4S8;fx!#>=3!#>@$<O1S8!$]-+2S8=!#943!#>E/88O2S8>!#>E2^O2Q8>!#>E288!#>E@!ul$O4O2S8?!#>E-!s^$8?!#>EWZ!z035afW!#<#,8@fVO2S8AO2S8B!v^+VQ3!#Am%7g!#>q'wO2S8C!t$&!#>A$5WO4S8DO4S8E!wjC!#?u4!sB%!#WS0Q1KfW!#4L,8F!#=p$rO4!{p%!s}/6u!#>y/Y!sQ%hO4S8G!#HZ;8@O2S8H!#HK'S8IO4O4fyQ8=fxQ2Ufz!#>j86`Q7eQ7}O3Q7p!#XD,80Q!yj$!yC4!#XDZ!#ID36|O1S8J!}$'K!s,%L!}B5M!s95N!}U'N!}U%OQ74Q!#Wk7!sd$!}U,!#IB-!t:$!#Wk/8JO1S8P!#Wk%8P!t'%!}'$R!}sB!}L%!xk&!#Dl2Q8!#::$!%1p'8!#Ps$8T!#Dr%!~&/!~#6>Q!}w1U!}wBOO2S8V!}w28=O2Q8V!}w4O!}wBR!}w+W!}w0OO1Q8W!}w?!|ME!#F{/Q8F!#E'$8XO2S8Y!#901S8Z!|n1a!|O-!{U,U!{U@75Q82!#Wa+8QO3S8[O3S8\Q8T!#Wa%8\!x$,!#EW$82O2Q!w{%Q8TQ7F!sl$E!sf$Q2wQ81!sD%!#W[-AES8]Q7p!#H?235O1S8^!#H?%8^!y{%_O2S8`O2S8aQ1!$%y4BMS8bg02BmS8cQ8X!}6-!s%~!s%]!#c,$!s$~!s$-S8dO2!vg%2S8e!#KR18cQ7oQ8dO2S8f!#K]28bf0!s`+gQ!sc+!#K]08bQ8f!sM+h!#K]+pO2S8ig02CKS8jQ7oO1!#D918bQ8i!sa&Q8h!#D92!sE&`!sE48a!s5&6_g02D]S8k!ya$!#D>&8_O3S8lO3S8mg02EIS8nQ7pQ8_!#DC,8mQ8h!#DC2y!#DE7g!#DEKz!#[s'!~=5!}X3!#5[1A!|Q&!#;A/8IO4S8o!}s9!#9cB!z3/2!s+1!s%'!#jd,8p!yQ5q!s95r!#9S&r!}Q%sQ6jQ8k!#986q!#9S/!#DE/p!sA&8_O4S8t!#[;H!#@h&8e!#@D:8CQ8D!#X,$!vS&!#C|5!#D#$;O1S8uO1S8v!uU+2S8w!#5w3!#930sO2S8x!#932UO2Q8x!#933s!#93At!#93'y!#93/sO1Q8y!#D+We!#BT'4?Q3b!y\&G!#CX'xO2S8z!s`7JQ3X!#[=$8{!#9L+|!#KY&S8}O4!#:PP1KfX!#C^+!#:\%~O2!x+6!si%!#[^0Q1K!#F=%X!#F=,90fWO2S91!|=-]!|=$!#F#'!s+%7!$U;0Z!sQ%QO4S92!#?t;90O2S93!#?_'O4S94O4fzQ8wfyQ2Uf{!#<%88kQ8YQ8lO3Q8e!#\D,7GQ8HQ5VO2S95Q!#:Z2Q9!uI$!$TN+9!$TN2Q8@!#j^&!sj$8O2O2S99Q!sP+8B!s2$b!s2%O2Q99Q7MfVQ8@!#kM68HO2Q!sm':Q2wQ8@!s6%!#5o&9!sn$!#6k'95!s5&!#>_%!uD$3S9;Q7P!uR'!sb,;Q8B!#6S2z!#6U7!%/'Kf{!$N,1!{]9!#If-bQ8cQ8~!#:w$9<Q8^O2S9=O2S9>!z<'!|-2S9?Q8zQ!{L'!xd;!#k]E2Q!#jx%9@!#6=39A!#6=%9AO2O3S9BQ!#js/!$cC,!sd$2O3Q7[Q7\O4S9C!#5}5!u+%!s2%!}c%!{>&!#9W&96!#9G'!uP0!#5o2>Q!#5_/9D!{U4!#5_/9BO2S9E!#5_2wO2Q9E!#5_29B!#5_@!uP$O4O2S9F!#5_-!s^$9F!#5_WO!y$6!#4B$Y!#4B29GQ!#A['S9HO2S9!#mm'4zQ4C!#3c$92O4S9!%%?&yO2S9K!tH7JQ3c!#6G$9L!#5:&S9M!#5=0a!#4d%!#6RO9G!#6;+!z}-!sR%!#Rx0!#6;+Y!#6;-NfXO2S9O!#6;,h!#6;$!#8b08!$+}0[!sQ%lO4S9P!#@T;9N!#@L,O4S9QO4f{Q9DfzQ2Uf|!#K;;93Q6xO3Q96!#68+g02FSS9RQ96Q9>O2S9SQ1!#zw59Og02GZS9TQ9H!u[%UO2S9V!#6R+W!#6R291Q9T!#5f%!t&%XO1S9Y!#5k$ZQ!sX&CQ9=!#G:2!t@$Q9Tf!$'j$2Q!t7+!#G<0!t4+9!%9@$2S9[O2Q9XQ5fQ9=g02H7S9\Q9<Q8^g02IAS9]!#4a$!#j`/!#i21g00Y5S9^!#gS%!#i<&!#hrZ!#hd%!#5}$_!#h]G9_!#h]1!#hX:!#hL+!|k$1HQ8d!#h=%f!$>:$;i2G6__sat!s6%Gi2H!s6%!$>I$HS9`O3!#l,3!ut4!u]L^!$FQ'!u'=!u$%!~h$a!tv'S9bO!$#N-9ZQ9!$w/$!#<J096O2S9cQ!y`%Q2w!xr$Y!#iy2g02JMS9dQ9cQ9!#uS$!su&!t+%S!s5&6_g02JjS9e!{k&3S9fg02KVS9g!{~'!tc,fQ9[!#<i2{!#<k7i!#<kK|OQS9h!~y09JQ!#5N'!#5+2!~k/OO2S9i!#B}'!#9s%!~q:!#<EG!sA02!s>7!s/$84O1S9jO1S9k!#<i-!$ya49!$ya49!$ya&9!$ya$9oQ7YQ9e!#=76m!#LN/!sA0l!#_>;!tb$2O3O4S9p!#=g6!v}C9V!vr6S9qf{!#=j3!#=m$uO1S9r!uZ+2S9s!#773!#=r0oO2S9t!#=r19DO2Q9t!#=r3!$yyA!u[$!#=r$u!#=r/oO1Q9u!#=rWr!#=r;Z!#=r3v!#=r+!#<'+5RQ4{!#;<$9P!#M2'zO2S9w!t?7JQ3M!#=i%x!#<h&S9y!#<k0a!#<:%!#=iPv!#=i,!#?R$S9z!#L:+7b!#=l8Z!#=l-{fYO2S9|!#=l,Q!tV$!#@/19L!#=l/\!sQ%WO4S9}!~#={O!#M{+O4S9~O4S:0f|Q9sf{Q2Uf}!#=o89eQ9iQ9IO3Q9V!#j[,9hQ!zl$!zE4!#WvE!~cG!s%$6{!~,$:!~6':2!s,%3!~P4:4!s955!~c&:5!~c$:6!#j`/!~H/!sd$!~c9:3O!#j`1:!t'$7!#j`%:!#v<$:8O4S:9!~iW!#?Q+!$8y$4O1S::O2O2S:;!#6x8!#3%2>Q!~y0:<!~yA:6O2S:=!~y3sO2Q:=!~y3:6!~yA:!#uT':>!~y/!s^$:>!~y9!z8$:<!z8@75Q9V!#i>+:8O3S:?O3S:@Q:;!#i>%:@!#=U3VO2Q!v^%Q:;Q7F!sl$E!sf$Q2wQ9U!sD%!#i>&!%pM%Q9d!#H3-O2S:AQ1C!$ne+|!#<u7j!#<uK}OQS:B!#5nRf0O2S:CO2S:D!#5L8!#5B'!#4x2!#3w39|!#Fq'!v?&!#JX'!yt&~O4!w^:!#GD'!vP&fY!%p},!#4o$:EO2S:F!vS,!udU!wQ,Z!wQ1G!#8D<!uvM1Kf0fYO2S:HQ9TQ:GO1S:I!v';!tt/!#7r@:H!#7Y<!#791:D!~,+!w1D!$nX$NO2S:JQ5u!$5>/Z!$5>6:K!$7c2^!$n}$:L!$6,%^O2!$7m/`!$o26:M!$7p0l!xU2N!$m{,!s<,O!$n'%:E!su3P!$n'0!$dX%!$n02:Q!$n0/!sm0!sF$R!$9J2!$9$'DO2S:S!vI&T!sg'S!$9W:F!$9W8:UQ5hfb!sm&V!vP&b!$9W1d!sa8W!{{$C!#ON5X9S:XQ1CQ!$n@$!{3$Yf!#Lm'O4S:Z!#LrH!$9:&g00aGS:[!s4$Qg02L_S:\!s4$!$mI$2!wZ+]Q6EO3O3S:^O3g00`=S:_!so&!s+%!sm%:]Q!$kT%QQ11!se%!s]$`Q6HO3S:a!#N:&S!#Fs$!#N<?!$9s$i2I4__x!#7v$IS:b!vA'!%y|$Kf0!~K,1!~K1cO2!}h'uf1!xy$S:d!#5`$e!tR&!$:A$!s+$IS:ff0fffe!$:Jfi2J!$i@%!ss%Ji2K!s7&!$k%$K!u9,XQ:A!tz+:FfX!#|0&3g00DUS:g!sO&YQ:GO!%Bj$!#9E&}!#9G7k!#9GK~OQS:h!#6_E]!#6_8[!w:1iO2S:j!#6b&6sQ5S!#4u$9}!#H$'{O2S:!%b}93p!#H$$:l!#_S-!#60:!xL+[!xL&mfZO2Q9TQ:i!#:='S:n!#6Q,!#nuU[!#Je1O2S:o!#9=5!si%8{Q:D!#^\$:p!#9N-!s+%9x!#=,/]!ti%bO4S:q!#9n;:mO2S:r!#9P,O4f}Q:<f|Q2Uf~!#8D8Y!$I&-Y!#4/1[!$I&E_!$I&$!sg%_!#8B1a!$I1B:NQ:PQ:QQ!#6q=!w{$s!tv-Q:s!#6n:G!#6n7Q5hfc!#6k%!%&W&c!ub2e!#6k7uQ!#6k7Q!#6GJ!#6'%HQ6QO3S:vQ!#5j2ag02MB!s1$^O2S:wO3!#5V%!zU%x!#5YI!#5Q$!#5N/9df0!uk&y!#3>&e!{^$cO1S:z!#?s&!#56/f0fgff!#53f!#5$$!#4u/!#Fu$N!#6q+!}N$Z!}N$!#Ac${Q!#A[+3Q!#5&$!#C$$N!#5&1~!#5+7l!#5+J!$Od$Q!#5&Eh!#5&8\!#5&0|O!#Dc'7aQ6u!~3%:q!#5#'|O2S:}!#3U83[!#5#%~!#31-:p!#48W\!#483!#6h5!#3n%L!#6'1f[Q!u@%!#U<%O4Q!#7'1:!$i9/f!$0W$!#7%@uf\!xP$!#6_/O4f~Q:<f}Q2U!wR$!#4M4g02Meg00K?S;0f[O1Q:hf~!xg:sQ:rQ:jQ:o!xrJ[fXQ!%bj$!t'%O2Q65Q67!#562!#F5$S;1!#3>%`!#591b!#FU6;2!$WG;:TQ:UQ:VQ:Wp-0!#3b6!$V'E!#l+9Jg00]gS;3!sE7f3O6S;4O7!$VgC!%1jH!%0[&O7!$Ur%!%/F$6VQ6WO4S;5!#4Y:i2L4__p!%-V$LS;6!u~'bQ6Yf1O2!%-f11O2S;7Q1Jf!s2$!#Hz/!#4d$LS;8f0Q1JffQ1kO2fffYO3!#4qd!y$6;1Q!xK~!xK>;4Q6K!x'/K!w=%!w-=!v~%!v{+f1Q6ZO2!vf$!vD$!ve5!vb$!w>+f!vgmfPfKfJfIfAfUg02O;S;9Q1]Q41!#:P$O2S;:Q45!s4%fZ!#eo$!&ES$[O2O2O4Q1aQ;:O1S;;O3f~O2g02PDS;<Q1Gf~O2f@g02QMS;=f~!~=$\fXfBO6Q1=Q1!&V3'FQ1Gf3O2S;>g02RkS;?Q1]Q!tK/_Q1Kf_!tK&`!tK&;;O3p+01Df4O3g02SoS;@Q1Gp+01Ef5O3!&HY%6fa!&HY%bQ1Cg02U3S;Afdf`!#XZ$!wZ$0O7g02VDQ1G!tK3bQ1Kfb!tK&cO2O2S;B!tN&S;Cp+01Gf7Q1KfeQ1tO2S;D!&Rc&!&Q%&a!&Q%1;EfTf2g00FLS;F!&M#'Q;DQ2qQ4TO1O2fb!#B:$;BQ;DO2S;GO2S;HQ5p!{3%!#5k2h!#C{-h!#5h1j!$f-Q!#CC'LO2S;I!#Co-;I!#Co:N!#Co;j!#FP-j!#Cl1l!s[7!#Ak%!#Cl5XQ1CQ:Yf1!#SY%3O2O4S;J!}zBg00\_S;K!#|RT!$f;120O2S;LO3Q6FQ:]!$f<H!#E/$]!#Sv%6Q!#TZ&!&Wg%2S;MO3O3S;N!#7n1S;O!#3e'!u3]!u921tO2O3S;P!s6'WO2!uFP!tu%;P!#9e2!#G1Ai2M4__x!#?2$MQ!xR,!&Ug&0!&Ug$1!yB&Kf1!},&2!},%Qf0!s/%R!|B,!sL%!}-$S!u@$f2!se+2!se&!%cl$;TQ;S!#:K7I!s+$Mf0fnfmfpfWO4!#6_dg00G`S;U!&^1$!}p$O2eQ1b!~N2g02WUS;VQ;EO1O1S;W!~[&;GO2!s[%g02X^S;XQ;CQ;DQ;WO3eO9!&]K%7!s9$EO4g02YjS;Y!#4o2cQ1Kfc!v%&d!#6<1Hf8fbfef`fHf3Q:tQ:u!#3`2i!#BM%Z!}w&i!#3c1k!#BM7[!#3fGMO2S;!$r4%;]!#3i&\!#3i:OO2S;!$rC7;_Q5hfk!sp&`!ty&kO2S;a!#3u/m!sd8!#]5$!#>WT!$-4BO!%LP,;c!#>h+NO8S;d!$qvD!&a,$0O2Q6\!zu/S;ef0fmf\!#O}f!xe6;ZQ!x0>;]Q;_Q;`Q;!#`e'!#T;=<!#6r]!#6/':]!#5w$fQ6F!#c40x!&]6%6I!#Bi-!#4m?!sk%!$4l'8S;g!#TyNJ!#cF,!#G1$hO!&eB$Q1JQ;Q!%X>2!#c-&;if0fpfmfZ!#G0g1!&b2/fO2O2Q!#?4-1KfdQ;hO2S;!#<o$fe!#5p'e!u4&!s\$S;kQ;j!sf$5pQ5h!#Yo%S;l!|U&e!#=I1g!|R8m!#3?2!~w%S;nQ;a!#38/m!#387o!#38>!~T&S;!#m8&;^!#3':Q!#?n7S;qQ5h!~]&S;r!uQ&m!uQ2o!sa8s!#I%&!s%2]Q68g00TPS;tg00U<S;u!&s0$8PS;v!s1%99!sR$!tE$wg00SgS;!{F$22Q4TO1S;yO2S;zO3Q!sd$Q!sD%4RO2S;{Q!sR+!%y8%;|O3O3g00UeS;}O2S;~!tW%Q;t!sg'v!s+$w!sb,;yO1S<0O2O3S<1!sM'!t'+3O2S<2O3O3Q!sy$<3!sy&!s/+!t3,~!sA3!sJ0!~f%O3!s$1!#CE2!#oy,4O2S<4f2!#oy+f1!sG05O2S<5f3!s5&6O2S<6O4O4S<7!#TDZ!$>kD!#A@'S<8!#b-A]Q6O!#CW&lO2S<9!#CE+<:!#4A+!tq9!#Ei]!tA%?O2S<;Q;LO3S<<!#Dn/!#6cR<9O3O3S<=Q6FQ<;!u=->!u=w!t|%;M!t|N;M!#Gj34O!zw$S<?!u+4@!u+x?!%c?0<A!sVB=!u\0S<B!#:F-!tf:c!sHC!#?`E!tA-C!suD!|7WE!w7$!{T'Q!#]z98O6S<D!ujE!uHF!xK+!#M&e;f!#lo$<E!zCN!xj%;f!#Lg,O8S<FO8!s$,!#?0F!#Lp$i2N4__x4!s4$Ni2O4__x5!s4$Oi2P4__x6!s4$P!#[~0!s%2bQ!%g7%f5O2O2S<G!#Mh+5!#Qf$<H!#Mk56O2S<IO2!s]%!sZ,6!sZ&Jf4!sZ+4!sZ&!sQ$f6!sW15Q!sm$3O2S<K!s:&3!sW&8!sW$5O2S<LO!'$U&4O2S<M!s3&7O!#b<$c!'+:$!s:$;!t,-Q1Kf8!st&9!uW%N!#@]$:!tm+:!sF&;!tg$<!#=X4<O!s5/!s+>!#Oy1!s+$N!s+$O!s+$P!#_},frQ1hO2frfsfqfpf<fof;fYfZf[f^fafffjO?!#Coe;UO4Q;X!#O>2eQ;k!#O0%Q!#Ch$3ei2Q2Hi!yE$Q!#]o%;!#^F%8fb!#^F%ef`O!$g_&!&}:'gO2S<P!&?B0t!$@3%!#V/%<QO2S<RO2S<!$Y}&!&7Q4:f0!&LI@!#nj-dO2S<TO2S<U!$ZH'<V!$ZH1fgQ<R!xG%!sA$!&Tb1!sp%cO2S<WO1S<XO!&?N/4ZQ!t'+!&?N&<W!u5,2a!sF,!&?F0<WO2S<Y!&TI3Q4\Q<WO1O1O4Q4]!s2%!&?;&9!u,/1tO2S<ZO2S<[!&T?-9Q<Z!#aZ%<X!#aN,<\Q23Q<XQ4TQ<[f1Q!&?;3<XO2S<]O2Q1!&?;/!s`$O2Q<]O3eQ!&T41!v1$!&?;1<Z!&?;,<^O1Q<[Q2sQ<ZQ<^!&?;%<Z!s5'b!s5%!&?;'<^!sg$!&?;&g!}]$t!&?;/<^Q2u!uz$!&?;J<PO2S<_!x[&S<`Q2w!xj'!&?;99Q<`!z+A<YO!&?;:9Q<S!scG!&3w$<P!$Dz+<QO3S<aO3S<bQ2|!sB$E!s<$O!&?;09Q<b!&Lm$O5S<c!t\0!s5$!&?;1p+01Ip+01Hp+0!#iA$Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~!&4o9!#vo5p+01JOQQ33!t+M!|m&hO2S<dQ<P!{G+9d!$&~'S<ef8f7!#{9/f!$0K4<f!%_,9!t{&OOp+01I!y,'!&zI1!$Og,37O1S<gO1S<h!$Nu12S<ip+01HQ2Uf:!$PbA!s%2>!$PS6!$\h-s!$P+,<j!tH21S<k!s95l!$PR%<l!#6@$mQ3@Q4pQ!&Vh'!%<7-<!$[\%S<n!sD'!&Ac,!t@$2O3Q<QO5S<o!%%eG!$l1&f7!$#X&!s5$!xP$O2S<p!$%$,V!$%$$<q!sL/EO2S<r!$$q26!&S/%<s!#6&&!}r$tQ:~!$%W$!se'GO2S<u!$%^88C!sk&v!tr&~O2S<w!t`-P!sG&x!sy/CO2S<y!ss34z!sR&z!t`'eO2Q9x!$8JM<f!vB4@O2S<{!t`-k!t4&|!sL/DO2S<!$+v1JQ5!%^>%<~Q<UQ:l!v71FO2S=!%O_7JQ7!%'C$S=1!th'dO2S=!&wN,3g!sH&3O4S=!s}-BO2S=5!v;4?!sU&6!w0&8O2S=7Q9L!$+$&!}09!|%-<hO1S=8O1S=9O1S=!'>L'O2S=;!}%5O7S=<!$V4/<mO2S=!$V42<iO2Q=!$V43<m!$V4@!{e$O4O2S=!$V4/!s^$=>O!&Gu3:!#7m&dQ<a!&]&'<TQ1!&Gu?<n!&GuC9LQ=7!yN%=5Q=6O4Q=0Q=4O4S=?!w`,HO2S=@!x_98!z{&=AQ<{Q<|O4S=BQ!yi+<~!xv&!#6x'f!#6x%O2!yo&O4S=C!$3^Sg!$3^;<pQ<qO4S=DQ!~\+!~K'f:O2S=E!~J'!~=2!~+'!#9/%iO2S=!{S$GQ<xO4S=HQ!}t+!}c'f9O2S=I!}e&S=J!uI$5p+01J!w~'iQ4I!#nq$I!&Ii$;!&Ii3=<O2S=K!&Ii$=!&v~-5\Q<PQ5_O2S=L!tk$!$y8/5afh!$8J/=MO!%@q/f!$HX$U!sr$dQ!sE+!&FZ3g!sm1NO2Q<_Q5ffgQ5gfgQ;lQ!#dV1;nQ!#d$=;pQ;qQ;rQ;s!tP$!$3^l!#SvA!&=[-h!$v0'O7S=!#z/+6S!%ayF1bQ!&:1'h!v5%PQ!&9j3r!$@0h!{&$!%aa3<_!w]/Q=N!%af5<_!&8F&!sE/=L!s5&!%Tv$<PQ6aO3S=QQ6c!yi$!&8%-=QQ=N!$v{1!{&$p!#C]Tw!#C]Jp+01KOQS=!%&n&!~f5!}{7!}U&e!#3J$!~$$S=SQ<uQ=JO4S=T!#8b$JQ!#8'$IQ2Uf;!$kjY!s>/>Q1YO1O1S=UO1S=!%y,1S=WO!#Az2=X!#Az%=XO2O3S=Y!%a_/!$k3-!sd$!$kN+!&\w-=U!#B:%=Z!&9X$=[!#Aw5=?Q!#7J'!#7$7=M!#6q/\Q2UQ=TO4S=]!vM%!#F;4!#;q0^!vl5!$j|1=YO2S=!%xq2=;O2Q=!%xq3=Y!#;n@!u\$!#;n$!%xq/!s^$=!%xqW9xQ=I!#8t%yQ<z!#8Q$=HO4S=a!#;6+IO2S=b!sl7!$o7$!y|$c!#9_+d!zb1a!zS$S=eO!$GWVh!%a@,=f!#KG&=g!#:}&!#=?,!x[&1!{}0!#vK$=3!xT%hQ!#=O1=A!sT0jO2S=iO2S=j!#=S%k!yQ0=E!yI+!|d%KQ!xv%JQ2Uf<!$n}86`Q<d!&;2$=M!$v7,=RQ!z&'!yc7!}QC!#Mf4!#Lk0!&:T'=!%%`4=!%%`4=!%%`&=!%%`$=o!$u{/!&'C-=m!}S=!%%`&77O4S=!%%H0!|s%!s2&S!#?U+!#?/6!xs&=fO2S=q!#Iw,!#4|&!#F`5>Q!#FP$!$uX-=s!}]EoO2S=!%%V2=^O2Q=!%%V3=!%%VA=!%%V'=!%%V/!s^$=!%%VE=aQ!|{+!|Y3!|+0fi!#;Q-!#8J'O4S=v!w--!{Y-!{322a!{35s!{3C75Q<dQ7DO3S=wQ=q!$v|%=!&/v'!#[J'dO2S=x!%{%,2Q=qQ7FQ<d!&9}-!~?-!%aH+Q5\!sS$mO2S=yQ!#Cm5Q1Kfi!~z/z!%+O$={O2S=|!#C{0Q=!%]c,7qQ!sF+!#C|&=g!%]>'=qO2S=}Q5fQ=fQ5g!s+$h!#Hv%!$#Q%f!$#Q1h!$#Q5!$%y2l!$Bt-lO2S=~!$&$/n!$BwZPO2S>0!tm-Q>0!$&/:RO!$Bw:n!uV/n!uV2p!s[7!#FCW!#EJ,!&$EH=PQ!&#s3sfg!#E8|=}!&#s&=g!#E35=}!&#s&!sE/=y!s5&!#8=$=qQ7}O3S>1Q6c!s4$!&#e->1Q=g!#E35Kp!#E8S!&$D9!#E55p+01L!%S?'!#3$J!#70-zO2S>!#Q^-!#3;>!#:[Q!s>-9jO1S>3O1S>!%1@1S>!&#u4>!%a|$AQ>!&Ls$>7!#E%/!#:T->5!#:T/!sA0!#4,$3S>8!&#e$>!%160!vMP=|O2S>:!vE4!#D~5!#:G->;!vd5!#:G1>7O2S><!#:G2sO2Q><!#:G2>7!#:G@>!%0|'>=!#:G-!s^$>=!#D~V:lQ=E!#D~%}Q<~O4Q=@Q=k!#^l-JO2S>>!si7JQ9w!#D{$>?!#C]BQ5afj!#;E+S>@O2S>A!#Cp'O4S>!'PQB>:!#Fy3!x8&vQ<tQ<!#Wh$>CQ!#Fz1=c!#Da/!#Eg$>D!#F{$>EQ<rQ!#Fj$!xg%LQ!xH%KQ2Uf=!#DP;>2!&#>$=|!%ad,8]Q=|Q8`O2S>FQ!#;L3!%@x-j!%@x2>!%Wl$S>H!%L,$>IO2S>J!#;_18cQ={!sO&K!#;j+8gQ!sQ+!%r=3>K!%r=&>L!#;}+!{\$MQ8jQ={!%r86>M!%r8&>LO!%r84>M!%r8&!sE/>F!s5&!%e%$=|Q8lO3S>NQ8n!s4$!%qx->NQ>L!#6V5Lp!#6[S!%rW9!#6X5p+01M!#6V'!z3/!yP/!y,%!yu&!#CO0>GO2S>OO2S>P!#CI'!yQ?!#6YW!s+'36!#65$Q!#6H4R!s95S!#6[&S!#5t$T!%r;/!#6@/R!#6[<Q!sA&8_O4S>U!#6X/!vOP>J!#Fd,!vA'!#I~5!#6[$8O1S>VO1S>!#W0+2S>X!}C7!#6e0TO2S>Y!#6e1>;O2Q>Y!#6e3T!#6eAU!#6e'Z!#6e/TO1Q>Z!#6eW!#9`%f;O2S>!$tL$Q<rQ<sO4Q=bQ>E!#6o-KO2S>\!ss7JQ:!#ok%>]!#5\7!#6o1k!#6o-^O2S>_O2!#5~%O4S>`!#6oBP!#8j3!sB%=AQ=2Q<|!sm%aQ!#8n1>?!#6o/l!#B\$6O4S>b!#8o0a!#8M'!y4%MQ!x]%LQ2Uf>!#6z88kQ>O!%q`$>J!#6z,9RQ>A!z1$S>cQ1!%bI5>^Q9T!#7'/k!#7'3d!%gq,>e!#Lu$S>f!$/I'>g!%bk2>@!%bk+!tL%hO1S>i!s`%jQ!sX&CQ>I!#7V+!tb1!%bk'!t7+!%bk3!t4%>I!t`'kO2Q>hQ5fQ>IQ9\Q>HQ8^Q9]Q>GQ8dQ9`O3Q!%^41>jQ>kO!%^44>AO2S>lQ!u%%Q2wQ>@!s3%!#8b09dQ>lQ>!&S~$!sp&!t#%c!s5&!%PC$!wL%3S>mQ9g!wZ'!tT,mQ>k!#8C5Mp!#8HS!%tG9!#8E5p+01N!#8C+!{_-!z|/!z\3!#8C-eO2S>n!#@>,!zo?!#8@<>!#8@6!#8U-!sA'!#Gr+S>o!#874!&'r4>q!#8J&q!#8J$r!%^7/!#8//p!#8J/!#fE-!t:$2O3Q>8O4S>!'Xb0!vVP>f!vK6!#8J2>Q!#8:0t!~[7!#8:0rO2S>u!#8:2XO2Q>u!#8:3r!#8:A!'Xm'>v!#8:/rO1Q>v!#8:V=3!#8:%<O2S>!#GF$Q=0Q=1O4Q>>Q>bO4S>x!#8=+LO2S>y!sv7JQ:}!#8=%z!#7&&S>{!#7,/!#8@1l!#8@-|O2S>}O!#7O&O4S>~!#fMM>dO!#z2+!#:K+!tI&cQ=GQ<q!s}$?0Q!#:O1>!%?a/f!#T-$<zO4S?1!#:P0a!#:-'!y:%NQ!xs%MQ2Uf?!#8P89eQ>_Q>nO3Q>f!&'20>_!#]^$?2Q!#8P7|f!#7>$?3!#7x'?4!#7x3^Q=x!sM%5Q!sE7f!#vK$?6!sD$bQ1:Q?6O2Q?5Q7MfhQ>!#tI%!#6f1_O2!t#+7Q2w!t7+!#5r&?7Q?6!#6V+?2!s5&!#`U$!uR%3S?8Q7P!u`'!sb,8Q?6!#6V5Np!#6[S!%n49!#6X5p+01O!#6V+!yu-!y&/!xb3M!vm1|!#=+2l!#=+2?9!%g',1O2S?:O2S?;!#@\-?<!yW?!#78B>!#7G32!s>62D!#6k%?=!s,%>!#7,3??!s95@!#7@%?@O2O3S?A!&+b;!sd$!#7@8!t:$!sA,!$9s'3C!s{%BO4S?!&,86>xQ!#3f'!#3D7?3!#3&,Q2UQ!vi,!#7V2!#7Y$VO1S?D!uX+2S?E!}i7!#7^/?AO2S?F!#7^2tO2Q?F!#7^2?A!#7^@?!&,F'?G!#7^-!s^$?G!#7^V<!#79%f=O2S?H!#5M%uQ<vO4Q>\Q?1O4S?I!#7^+MO2S?J!sv7!&,8&}!#6<%S?K!#6?&S?L!#6B/2a!#W+$?MO!#vjP?9!#7C+!#9T%S?N!#=%,?Q=jQ=!$eC$?OQ!#9X1>!#qk/f!%N+$<~O4S?P!#9V;!%nw$m!#9Y,?Q!}q3m!}q4R!#Gw,?S!s]%TO2S?U!#:8-?V!z1%OQ!yb%NQ2Uf@!#o8;>}Q=FO3Q?3!#8M0?;Q=FO2S?!$P4&!#8M0?TfjO2S?XO2S?!+L''S?!+N?2Q?:!#Xt&!st$[!#7Z$\Q!sP7!#9H&]!sD$!#8[$!$OL&:Q?]Q?]O3eQ?\Q7MfiQ?:!#8j6?;O2Q!t6'^Q2wQ?:!s6%!#8-'^!so&!s5&W!s5&!v/%!uo%3S?_Q7P!u}'!sb,_Q?]!#8j5Op!#8oS!%j'9!#8l5p+01POQS?`!z90?IQ!|E+!{t3!z'1?Q!wt%aO2S?bO2!#?U%O4S?cQ2UQ!yJA!#HRZ!s>$!#8-&d!#7s4e!s95f!#8-&f!#71$g!#8-/!#HH-!sd$!#Yl8!t:$2O3Q!#7p$h!#7p/!ug%!s2&!~+-!}d8?Y!|h+S?!&iw$?j!vG%!#7v2>Q!#7n0k!}27!#7n0gO2S?l!#7n1?EO2Q?l!#7n3g!#7nAh!#7n'm!#7n/gO1Q?m!#7nW|!#6|%>O2S?n!#5x%@Q=AO4Q>yQ?PO4S?o!#7n+NO2S?p!sv7JQ<!#iV%?q!#6c+r!#6c/!#5v4n!#5v-sfkO2S?tO!#XP&!wT%u!#88NR!#HU,!#:-$S?v!#B;+>]Q>DQ<zO4O4Q!#:/1?K!#85/o!#85$sO4S?wQ=bQ!#9m$!|T%PQ!xl%OQ2UfA!#6x;?UQ=iO3Q?Y!$/?,?`Q!yx'!yY7!#d/E!#B[<!&iq%?x!}-5y!s95z!}A'z!}A%{!&iq;!sd$!#BI9x!sA&8QO4S?|!}A<!s8&N!y%??a!%s%%S?}!xs+!zH$iO4S?~O4S@0!}T9!v&1<gO1S@!u`'@2!um+2S@3!}nE{O2S@4!}n3kO2Q@4!}n4{!}nB|!}n'@5!}n0{O1Q@5!}n?!{b5!{322a!{34!zk%!s2%!#8u41KQ?s!#?n2n!#?n2@6!#Ja0f!$MJ&!#Qz%@7!{o,!vm%!{oCbQ8[O3S@8Q?}!$/{%@8!#=n3b!&j9+?}Q7FQ?b!&j9-!y4'6!|Z/!x~'!xE7!|ZC!#L7:!s;$!&/k%@9!|G4@:!s95;!|Z&@;!|Z$@<!&/k;!sd$!#:u8!t:$2O3Q:8O4S@=!#Kg5!#>PMX!%}G%S@>!#>N,Q2UQ?~!#>K&!#;&4!|:1?!|:D@<O2S@@!|:2@3O2Q@@!|:3@<!|:A!ui$!|:%A!|:/!s^$@A!#;&D?oQ!#:>'!#9t2a!#9K'!|dC!vg2t!&$F+!||%S@BQ?JQ!{m0?!{mGYQ:?O3S@CQ@>!{m'C!{m4Y!&0h+@>!{m$Y!&0h-!xG'!&0h5!#K6,O2S@DQ!%hE,!tv$p!#FGS!%w$9!#FD5p+01QOQS@E!w\O!#4N3!#4Q&!#lV$fkO2S@F!&,R+!x25!wS%!t+&!#5T<@F!#4q,!x#D!#mp'!&1?&m!%w%$@G!vr,!u_df0Q9T!x+,n!x+1HO1S@I!uy'J!uy?!{,G1Kf0fk!#6`'!{3+!v[IJ!v[W!%Fx$!$>%1q!%@|$@!%%x$Ifq!%M=1s!%A'6@L!%vzS!t3$M!%?6$@N!t-&@M!$>;:YO!%AD7@OQ5hfu!sm&P!u&&u!$>A1w!sa8QQ:bQ:ff0fzfwO!%tFx1KfjQ@DO!%tF&@Gfj!&&='Q!&&8'kQ@HO2!~m3Qp!~rT!%o&:!~o5p+01ROQS@R!#KOEq!z+%f?O2S@!+jN$Q=bQ=c!z^%?w!#~3-OO2S@T!ss7JQ<{!#KL$@U!#]#-!{z=!s%$ufo!~<$!}D0o!}D/O1O2flO2S@V!%z|$@W!|Q-!#\|O@6O2S@X!#]#'!#N,+!tt&zQ:D!#\N$@YO4Q!#N-1?q!st/fp!~p%1O4S@Z!#3w;@VO2S@[!#3B,!}x%Q!}x&PQ2UfB!}x6!$Hi$NO2Q=~!{X0n!$IKEr!$IK-r!~E2t!&&>fXO2S@\!$IT-@!%Xb;ZO!$IT:v!~<&!%YN%fv!~<2x!~<8^Q!%9N%!&&>Z!&&03!%d,%`Q!&&%$HO3Q!&%{^!&%q'1KQ:dQ:zO2f0!&%p:{fxO!&%p{!%\]$!}#0n!#<=%_Q!#;%&!&%p3!z7&!#4b1Rp!#4gW@!#4gJp+01S!&&<F!$y['@O2S@`!~+%>>Q>?!}k%@Z!#4b-PO2S@a!~|9<!&7{%@b!~l/@YO!$aIVo!$uB;!#6N,!#3Q%K!#5f1fm!#5U+p!#?s0c!#>r&s!td$!#6}1@U!#4C/q!sQ%!#6{Eufp!#6x'@cO1O2!#{F$!#6Y,!#4X$R!#4X%QQ2UfC!#4X4g02[DQ;0foO1Q@RfBfB!y?YGQ@[f?Q@X!yLIlfofjQ!&&l'o!w>$!$tv$!#5d1s!#5d-s!#5d1u!$X-N@NQ@OQ@PQ@QQ;6Q!&##&z!%BD$zfnO!%{>fc!&36%Qf>Q!%{9$!%B3-l!#yr$!%D}$oO2S@d!%jN'fBO2Q!%z|$BO2g02\Z!%yf%RfBflQ@dfPf<O7Q;=fB!v`$ofjf9O!%{70;>Q!%{$4qQ1Kfq!tE&tO!%kj+fGf4O3Q;@Q1GfH!%zu/s!%CU%!%[3$Afwfr!%zp0Q!%lz4tQ1Kft!t6&wO2S@e!t9,Jf7fu!su+xft!su/S@ffCf2!we&!xr2{!#Fz%g!xu&{!xu2}!#Fz7h!$^$G_O2S@i!#:i%!#:\&@i!#;U:aO2S@k!#:x7lQ5hf}!sp&m!ty&}O2S@n!sr/!|/$!sg8oQ!$^=@!%l@$!&+,<S@pQ;ef0p+01Afq!#:7f!wV6@gQ!vy>@jQ@lQ@mQ!uD&!#>#?!%j6$!&-NAIS@qQ;i!uM%!$]8%oO!%iXtwO2!%iX4w!%iX$@r!ww$fv!#48%Kfv!{K&yO2S@sO2S@tQ@r!si$!%i[$!#LJ$S@!+H8%fw!#AT1y!xq8v!{a3!{A%S@wQ@n!{Z/!y\&!{]6x!{]?!zy&S@y!{P'k!{P;c!#O@9zQ5h!{&,S@{!sb%p!'j;%!{P2B!sj8|!%ig=!%g;T!sJ5!%gMA!%fXD!%e/D!%a4D!%c\[<BQ<A!%]hD!%_]D!%`v,!%\3Z!s+$N!s+$O!s+$!%[s?!%[b'<Hf3!|:+!%ZK&4O2S@}!%[X1<J!&&057O2S@~!%[Q-<LQ<KO!%Z_&6!s0+5O2SA0Q!%Ywwp+01D!&;?$!$IF&!$9x+Bf<p+01Cf;fkflfmfpfsfvf|!%Z1~vQ@t!&8%&A1Q!#4D$3e!wX$!%Z-27fu!#=W'@fO7g02]hSA2Q!&994v!#5#$!#=B,SA3p+01[fKQ1KfyQ2;O2SA4!%VS%2<Q2>frO!,Yw,SA5fXfFfEQ@]Q@^!#4t2|!#CK-|!#=T1~!$tSZ`O2SA6!#L]%!st$A6!#4|:b!#Q};~!sg-f~!#4p4A!s^7!{[,!#:|1!&88CQ!&61,!&C?:!&6Hj!w}%7O3SA8!s9&3GO2!&6KUA8!%=9'g02_9!sW7O5!&6hJ!#3a$SA9!vf,;R!&4%/1Kf1!u5&:!u&$!#3'&;TQA!#lR$5p!wZ-!~52SA;!#>n$!$u,+Efk!&65fQ;XQA3QA4Q2qQ;VQA!$sE$3eO:Q!,cp$KQA4QA5O4Q!|{%A1fLf9Q1Kfz!uH&<!|V0s!|V1=f0f4f3Q@uQ!#>L1@wQ!#=s=@yQ@zQ@{Q@|QA9Q!uw'E!uw+F!uwn1QA<!uw'=!uw39QA<QA=O4g02_]!#3s2xQ1KfxQ@sO2O4SA>!sF3w!#BU$!#8V$zO2SA?!sP%@!sP2Q1Kf{!vp$!s0%!#w4-!,gt,AA!#5+'O3O3SA!v'$]fMf:g02`gSAC!t#&A>!#5R%DQ!sK+!&Ha$b2SAE!tw3y!#5q$!tm%!u\:!u<%{O2SAF!sM6Q1Kf|!u9+|Q!tz2f0O2SAGg00FgSAH!|%$!&N$%|O2SAIQ1Jf|Q1hO2SAJQ1bg02c8SAK!&Rm$fz!%qL$Hf1!z<%AFO2SALO2O2O1!|N$Q!sj%}!sj&MQ!t41}O2SAN!sH&kO2SAOQ1bQ!t/+|!#={$Hf3!u6%!ue%}!t/$!t3/!si$~!si&PQAH!si,~f5!si%5Q1Kf~!si%p!#Dz$!sl'SAQ!tE0}!sZ0}!sZ,A!sZ/R!sZ/Q!#W[$B!}8&S!sh/!s?%AA!u'0O2SAT!sh$Q!u;&!tR1~!#?j%f6!u-2BO2SAU!sr+!tR5!#7=&V!sh/!s?%!tR6W!vL/!v6$!%u$$Hf7!s]&@!tJ,C!uv/X!tJ6D!tJ&Y!sk3D!tJ3SAZ!sf/!v|$!s[3AQ!u_-!vC%!tC7E!tC&[f8!sf%8!s?+!tC4\!ue/!sM&F!sf&]f9!sf%9!s?+!sf,SA^Q5p!u%3C!sY3C!vK,D!vK,!u3&^Q5pg02cQSA_!u5/!sY+F!wZ%`!se&SAa!vy/!sM+GO2SAbO2SAcp!%cj%Ad!ti3E!%y|$Hf;QA`!tU0aQ!tM/!,y|$!tL&SAe!v6/!t3%fp!%G6%Ag!t33F!%{;%f<QAf!t30e!t30J!t31h!t3/!uM+!,k,$Aip!%&P%Aj!t=3Gf=!t=%=!sd&G!sd,HO2SAk!w82h!s_&Hf>O2SAlQ1Hf?!uo+!sb+J!s]%SAmf:Q;F!s[&J!-#V$Hf@!u<+!sX+K!sX%f1f0O4O1i2R3H1!&av$Ri2S3H1!''`$SSAnQAlQAmg02cmSAo!#Q_/Ap!to+?O2SAq!t=/!to-LO2SAr!tr%sf9!tr/AO2SAtQ1HfA!tu5MO2SAu!s^%v!t{'!tt'T2H!#e|$TSAwQAqQAsQ!tn3x!wp,M!|5&yf@O2SAz!tA/N!|8&SA{f8!tl%!s@&O!s\&|fB!vk%B!s?+A!u1$}!vd,!tg'U2H!&+u$USA~QAzQA{!tg3B0Q;F!y20KfA!t/%!tb'KQ!vP%O2SB1O1SB2Q5pQB1!#9z$!vt$fBO2SB3!te/LQ!vN%QAoQ!s@%C!uv+!vu+NO2SB4!xo$5!-%r$HfD!v%+!sM+OO2SB!#QB$!u5'f0!sV$Aog02dJQAof0O2SB!+mb$Si2V2H!#Az$Vi2W3H1!#cD$W!v8%f0O!v6%VQB2eQ;U!#BN%U!s+$T!sj%SB7i2X2H!#G7$XQAjQB7!s2%foO6SB8i2Y2H8!s9$YQAgQB!s2&!sE%9i2Z2H!&1/$ZQAdQB!sp%ZfoO6i2[2H!st%[!tX%!tb+Z!wx%!tr,!s+$Tf4O5i2\2H!u@%\i2]2H!xX%]fpO5i2^2H!|:%^i2_1H!s1$_fpO5Q!#AJ4zQAL!#fm&1O2ei2`2Hx!sY$`!s+$1g02diSB:QADQABO2efHO6Q!#Bb+@!#Bb$B;QABfMf:Q1CQAGQAHQAIQAJ!#3x-fy!#@n/y!#?e%|!yi%<!#3o/IQ!#@k$ANQ!#@R1{!#@R/{!sk&~O!#8k2NQ!#@H%QQ!#>W%R!#>W'!#=<%XQ!#;{%X!#;T'!#:o%!#::6B!#::2B!zX,EO!#::6QA_QAaQ!#9B4D!#9B,cO!#9B3AeQ!#8i4E!#8i+!tM%EQ!#7E3e!sd$hQ!#884F!#88+Ai!sZ0hQAnQApQAwQAxQA~Q!~i/AtQAvO2SB=O1SB>!~O$=!~O,K!~O%?!~O/KQ!~$%!~O$?!~O/LQ!}s%f4!~B3!~i-PO2SB@!~B9Q!~6&!}P%!{w%!~%6>!~%=A!sJ$!}{%!s2&!}\%B!s3$!}u%!s2&!s?%C!s3$!}o%!s2&foO!~,%!}iN!s0$\!s+$!}]$!s0$^!s+$!}R;yQB<!}R/!sS$!}L&QB:Q!}%$O2ef5O6O6Q;?!#Lt':O3g02en!#t<%^fNf;fHf5O6Q!&o9'^f;O3!#uG4!#Ho$!#LP&}!#LP-SBD!zA$;?QBDf<f<O!,9='2g8Q5aQ!-6J%ZO1SBEQ2FQBE!#Ka&Q2G!s4-O2O3SBFO2Q3CO2SBGO1SB!+gJ6MQ1fO1SBIO2SB!%?],bQ1:QBJO!$d@&!sU%BGO2QBJ!$cW+BH!s5&2yQ1!-6c$2h?Q1AQBEQ2EQBFQ1`Q2EQ1IO2O5O3SBKg02hgQBF!%?e,BKQBJ!$cq5`p+01_!vl$!w?$p+01\p+01[p+01Zp+01Yp+01Xp+01Wp+0!#]7$!#?0$p+!%?;Wp!&1a-!#}J'p+01a!&1A'!t\L!vV%p!&$h%B!%;N%f~O2f=!vr&9df{!#_7%SBMf<f;!$&e/}!&1N4B!#=B$p!u`h!&1{$`!x~-!$QR3@1O1SBOO1SB!+h#,O2SBQp+01_Q!%/l?!$R:,!%n<3BR!$Qd%BR!zp%Sg02inQ=ZQBFO2SBT!&0CG@bQ!%<O&!$/N'XO2SB!$-q'JQ=b!$/B$BV!sL/\O2SBW!$/32?J!sR&X!$,A%BJO2SB!,}o,<r!sH&!+vp$!sv+^O2SB[!$018@T!sZ&\!sV,VO!&,;,<u!sG&]!sy/ZO2SB^!ss3>!-%i%B_!tq'M!sq0y!sE&`!$>UMBN!&0^3WO2SBa!vd-!,$/%Bb!sL/[O2SBc!tq4!tR'dQ?H!ti-!%/E%Be!vY1]O2SBf!tn9?!$4G%Bg!ty'L!ud/=0!sE&h!sw/YO2SBi!td4>!sR&jQ>!&4i,=5!s=&k!$2K-!{}5!{1$BPO1SBl!{p/m!{p5!$WF1BSO2SBnO!$WF0BQO2QBn!$WF2BS!$WF@!|#$O4O2SBoO!$WF,!s^$Bo!$kJVBkQ!%4h&BiQBjO4SBpQ!wX+BgQ2aQBh!w{1_O2SBq!w{9@!&5l%BrQBaQ!yH$!y;+BdQ!$7'-9df|!#5Z%O2Q!y0%SBs!$9lU~!$9l;BUQ!~Z$!~M+BXQ?nQ!}x%SBtQ!}n2!}]'!#7i+AO2SBuO2Q!}W$!}J+B_Q?HQB`O4SBv!ss%w!yU%aQ!y-%`Q!%5,9BKQBJ!${S0BL!#3t%xQ!#=D4K!tU$QB!#Vw$By!${S'Bz!${%1p+01!+9:&!sv%{!sZ%|Q!sR:!s{'}!sG$!#>>$}O2QB|Q7MQB!$$]&!${L4!}B$!t,'~Q2w!sv&{!$zj,B~QB}!#>u,x!s5&!$\}$!uj%3SC0Q7P!ux'!sb+C0QB}!#>[5ap!#>`W!#;~ip!#>`0p+01b!+:P7!|S2BY!|S'BqQBsO4SC1Q2UQ!yJA!${^H!$qU4!s>-6!${J'SC2!#<v0O1SC3!s954!#=3%C4O2O3SC5!${h/!&Fi-C!#EI%!sA72!sA0!%y|'5IO!'|>$C6!#=z/!v+%!vM&!}K=By!}>-!},%!v^'!#@X4!#7Q/C7!v}5!#7Q1C5O2SC8!#7Q2mO2QC8!#7Q2C5!#7Q@!uV$O4O2SC9!#7Q-!s^$C9!#7QW`Q!%4[&B^QB_O4SC:!vI,B\!y|$]!#7Q0`O2SC;!sz7J!sK,Q!%4l&C<!#6/7!#7[1}!#7[,!#6F$C=O4SC>!#7^R!|\$!#7a<!#:-$!|V0@S!|V&SC?Q!#9y1BrQ2!#9h$SC@!#9k/?nQBeO4SCA!yH,bQ!y%%aQ!%4+?BuQBJO3QBy!#7W,2Ag02jZSCB!&_o0!#NR+2!#NR0CCO2SCDO!%F$6!%#h'CE!#8#'CF!#7S0IO2SCG!sc+Q2Af0Q!sv$!s[,!%4\21I!sH$O2QCF!#8$%CEO2!#7n2CGO2!sO&SCHQ2w!s_+!#70'H!t4$!#7l&2AQCG!tK,eQCBg02k?O6!vQ&CB!&Yy+CCO3O3SCIQ7F!s?$E!s9%!t&+IQCE!#845bp!#89W!$mwUp!#89Gp+01c!#87'!{P/!zF9!{P-!#]k&B!x3$JO2SCKO2!#AP'!zR%SCL!zU?!$y@E!#8W'!#8?,!+mF4C!+mF&CN!zW%!+mF0!&2L-C!+mF01!sA'!}[$3QCCO4SCP!#Nh;!#4I1!v0%CEO2SCQ!#4T&C;QC=!#Cu$!uv,!#HJ5!#7u$O!u8%R!#7|-S!vJ5!#7|2OO2SCT!#7|1C7O2QCT!#7|3!+lqA!uf$!#7|$U!#7|/OO1QCU!#7|WeQ!%4i&BcQBdO4SCVQBqQC@!#7n-aO2SCW!sl7!#7n,R!#7n'X!#6<7!#7n1~!#7n,!#6S%Y!#HKT!|;$!#7k<!#:H$!xz0@`!xo-!t,/C<!|H6C!|H&ZO2SC[O2!#:=4@S!#9~%O4SC\!y^%cQ!y2%b!${Y:CIQCE!#7z/QCK!#7u32!|y7r!|_/]!s/'^!#8F%C!+o-$C_O2SC`O2SC!+o-';Q1=O1SCbQ3}QCbg02lESCcQ1GfA!-1b'MQ1=g02mESCdfAf0g02nIQ2>Q2?Q1Ag02oFQC!,}$$2SCeO3O2Q2T!t$&fn010!s#$201!&q|%=QCdfA!&mg%AV!&mg,CgO1SChQ2d!sx$SCiO3SCj!$ev$!#:#$k!#9M2CJQC!%xZ$CkQ2u!#52&QC^O3!u[$CQAS!sO'^!$e%,AVQ1CQ1UQ!uu'Q!up%BQ:C!uq-QCd!s9%!uQ&!uI=B!uI'Y!&o8,1SClQ!u>%mO2SCn!$|9/EQCiQ1E!tT8!uX%AYO2SCo!t_4Cof0!t^9CnO3i2a1l!t6$aQ2@Q3}Q4qQ3}!t6/f!u00Co!ts&p!sy;!wG%g02onSCq!u'$!x7&ChO2!s0%!u%&VO2SCrO2QCi!s%$q!ww$EQ1=!#y|%Cs!sV$O1!s,+hQCr!#>S&s!$Bj%!sB%!&sC%:QCrQChQ2sQCg!yL$tQ1C!s2&AV!&s['!}X%1KQ2!-4m-CtO2QCg!y6&C!sC/3O4SCu!sf&!sr&b!s2%O2SCv!&t%'8!s>$EQCiO2O8!yq$=QCj!uz&r!v^$!ys&=QCmQ1=!w5&!w,$f0O2!w7,C!yA'[!yA1w!sl%!{V'4Q2b!y%$nO2QCpf0O!#p#$_!y;&!tF$!-t8$30K!s8%AV!$?l/{O2SCx!$?o,CyQ23QCxQ2>QCrf!+f<$!&x{/CxO2SCz!#k;%!&x{+!s`$O2QCzO!-984Cx!&x{-!x>&sQAV!w=$t!v{,CgQCv!w5&!x+%Cu!&x,/Ceg031]!#3Z$6!}p$Z!}p$!uu-!#Db2KO2!~d&SC{Q2w!~t+6!|i6@QC{!|^2!s9$!~?D@!w|'S!w|/!wy&SC|!#Ej%!t=5a!t=5a!t=<!sn%!&cE$CK!#F9,_O3SC}O3SC~Q2|!sB$E!s<$!u\'g032i!tA&~!xN$eO5SD!sy'!ti%!s5$QCb!#F`2cp!#FeW!$mhUp!#FeJp+01d!#Wt7!#?x$!#<_%rQCQQBb!#=W$WQ!#>r&C\O4SD1p!#<k;!#FC9!#We4>!s/:!#mj,!#<e$SD!#Wy,SD!#Ws3!s$3SD!#X'&D!#X'$D5g0348Q3A!#Wj5D3!#Wj81MQD!#X,&C_O4SD!#Wr&!ut'!#W24!#F4/D7!v;'QCj!#@%+SD8!#F8/D5O2SD9!#F82SO2QD9!#F82D!#W6AD!#W6'D:!#F8-!s^$D:O3dg034dQ!&qB,A!{{'[QC}O3!{G%QCjQ1=!&qB5!#Da;!yK%ZQ!%/~&BWQBX!#D&-C<!yg$V!#W_0bO2SD!#W_BS!#E=>!#Dy-9dp!$eA'!#Fo$!+kXT!#Fl'B!#Fl<!#I8$!|;0!si$fA!#OY%!|B%!t4/C!#YV0!t1%D!#eo%O2!#XR5`!#H}%!#Wq&d!wo'S!&q3'c!&q3$0!&q33D8O2SD<!&q3$D<O1O;g0366!#:k'Cyf7O5!$-`$Q1IQAVO!$b4%!#Dj%;VQC!%T<$2!+fa%g037B!#A{$ClQ1_!#D{$D=f>Q;Ug038T!sC%AY!#;q/|O2SD>!#;q,D?Q23QD>Q2nQD=O1f8!#;s4D>O2SD@!#;s3!sb$O2QD@O!-c1'2nQD!%pX$:O7!'t0$!#B\%lQ2\!t1$SDAO3!u8$9cQ1GfCQA[!ts0}O2SDB!ts/C!ts$BQD=f9!tn6BO2SDD!tn5!'T,$QDD!tn1B!vf$;UO;!$UL$!#@<$CwQDAO3QA[g03:o!sd%QD=O3O4g03<6SDEQA]Q2qQ2>O1SDF!#;h&Q2qg011VQ1<QDAO2O1SDGf2Q6VO6!x@&1K!sa'!#57$2g03=DSDH!z:&G!$@Y$DIQ!s}-DGf3!sk,KQ1KQDI!sk,QDG!x}&!#DH/HQCtO!%0H%!s6%!t%%J!#DZ,DK!#DU%H!#DU1g03>RSDL!vh$CQDKQDJO!uY$T!'z-$DMQ1;!s1&Ng03?TSDO!t;,J!t;&P!t;/QQDG!sC$g03@`!w{$!$PW%DR!s4&AAO2SDSQ2T!$`%$!s-'DMO5SDTf3f!$u5$!td%QQDPO3!|>$!%@`%!s:$GO2SDU!tX+A!+~A$DVQ1b!$:b%5p!$Nj$DWO2SDXO2f1Q;FQDVQDX!#CH%!sr%3!vy$KQDP!s1$SDY!s}+!#HF$!s<%ZO2SD[g03AcSD\Q1!$e0'Kf0!sI$!#RW$SD]!u'%f1O6!ws&D[QDY!wL&J!sx&3O4O6Q;FQ5pQDWQ;U!s2&5p!s2$UO4SD^O4SD_O4!wr$B@SD`!sh%DQQDUQDTO4eO7g03CBSDaQ!wB,!sA$QDE!u>&K!wG&b!z/27!zt2Db!zt/Q!zo+L!sf&c!sf28!zo3c!zoDM!zo+Ay!yM/d!v<&M!zb2Q!z],dQAy!z]$DMQDNQ!zH%A|!sl/e!uw&OQ!y]4eQA|!y]3e!y]&fQA}O3SDgQ!y=-g!y=1e!y=+A|!y#&h!uJ&OQ!y2%iQ!y,+D]!t@%!xr/iQDh!u\&O!xr0!xP%Q!xK%O!te$f!xK'QDaQ!uM0O4!uK$!u=,p!%B~$!wg$jQDjO3SDk!sG5!}'%lQDlO3SDmQ!{|%n!$~E$;FQDkQDn!#P8%Dj!%#G$!sM$!s:'lO2QD^!tx$;U!zO$DHSDo!t+%!$<;1DjQDl!'Mj&1]g03EKSDpg03FOSDqQDRQ!~^5!+//$Dp!#8T$rO3SDseQDsg03GSSDt!$=H4p!%8?$!uq$u!s6+!$=Q-DvfOf!y?$Du!y?/wQDA!sT%DTQDrf1f0fBQ6VO<Q;?QDvfOQCdfOQ2pQDwO1QDAO3O3!w@&5p!y>$SDxQ1bQ!s+%!w62R!td&yQDyO3SDz!sG5!wW%{QD{O3SD|!wW&}O2SD~!#4g$E0!wM%!t>$Q;U!y?$SE!z]%xQE0Q!s2&~!x2'zQD}!wv'y!x2&|!x2-{!x21!z5%!x1$R!v|2!z,%!{F'B@!$g;5p!$Q[$Kp!$Qc0QO2SE2!$gk6DyQD{!$g],Q1]QDpQDq!#8X3!y04SE!sT'E3QDrO3O3SE4O3SE5eQE5Q!y44!zU&!{c&!t^8!uY1!u6+RO!u38!sN%S!xF%E!$d9&S!$j%2SE7p+024fQQ1KQE6!z3-E8!z3&SQDTQE4f3f0fF!z3+!s_&QCdfQQ2pQE8!z6+g03H^!$F>$25fR!#Td%!tP%T!$F3$!#7^+1SE9QDAfF!$Ft,25QCdfRQ!s@$!wA$CdfS!sn0U!sn4!#AX$1=!yS$!#[6$1U!s0$QCdfT!sd0V!sd9O!/-z+!tT%!#f}/I!#wo&IO2O3SE:O2SE!v}$<Q!#w0&g03IhSE=Q19f0g03JMSE>Q19g03K2SE?O2SE@!v@$KWSE!t4$6O1!#wY1CE!sv+Q!sq$!t^&6QE;O2Q!sw$f0O2O3Q!si9C!$}6'25O2SEB!y$$!sv-:C!sl%!#q7$EC!sp6!#i~%!u~%!t]1f0Q!sY8!u6'!s>%5O1!s^+f0!sS7b!sS0O2!t+%!t@%EC!vD$L]!sD'!$37&EBO2g03Mh!s?-KQEB!w]$g03O6QEB!$J3,!ug%!#]G'EB!vc$O2!u9/5!#^z$!sW/E<!sG6E?g03OWO6!#Mw$!y:&!#[g&E:O3SEDO3SEEQ2|!sD&E!s>$!t]2EEQE@!t+/!#{9428p+02!|s$6!sK$p+024p+023p+02!sI$1p+020p+01op+01np+01fp+01ep+01dp!#\E\!$Ly1Up+01Tp+01Sp!%Qk%29OQSEF!#S3<!#S?0B!/EP$!#R\%S!$DQ220O2SEG!sV,CW!#th$EH!sL/4O2SEI!#TC7p+01!,U2&SEJQCQ!tK-f!s=&K!#VR/26O2SEL!u#9!s{+!'3D&SEM!s;,nO2SEN!t0-!/F@%EO!t-/2O2SEP!t$<!/J+'EQ!#UI/!#WC$!-cY&SER!$E|-B!,DN%ES!#WW\V!$Ot4ET!$I+3oO2SE!$Lj,C;!tH&!$Lj-23O2SEW!uZ<d!uZ+XQ3t!u=-!xN'Y!wY15O2SEZ!wYB!'T`&SE[!uW0!uT%X!$?k&E\!vW0!+Z9%E!$M--21O2SE!$M-3D!ua'_Q3K!si-!-oM%E!$L~%O4SEap+028QD!}`$7Q2Uf2!$Q{A!$&~'!&8p4Eb!#bn%Eb!#9Z$cg03P]!$&Q21M!sc%!$&l,!$31+!s4,!#8p$:O3SEd!#bp%!t}'!#74'!u+5O7SEe!#bW/EcO2SEf!#bW1D7O2QEf!#bW2Ec!#bW@!tY$O!~#$g!#bW-!s^$Eg!$%iVE`Q!/X8&E^QE_O4Q!yY+E[QCQQE!$:d027O2SEh!y|Bh!y|+iQEUQ!{]$!{P+EX!}i6U!}i+jO2Q!{A%!}XYW!}X6k!}X'EGQEHO4Q!#5`'EJQ3_Q!#54%!#5#1!#4d&!|10Y!|1+lO2QEOO4Q!#4V'EQQ3tQ!#3e&O4SEmp+029f0!yQ%2Uf3!$%v5!#@7%!#;^&6QEDO3!#;+-6O1f0O5g03QIQ1GQEFQEeg03ROSE!-:i$:g03RiSEo!s4%Q!s/]=!s%$b!yt$!yWG_Q!/^/%!y9,9O2SEp!y,6!+uE&SE!'d`-2=O2SE!'d`3E!/_-%Es!zE$[!zE1?!#4N+!s]2G!xX&hQEi!sX/;O2SEt!sU3!tj+l!tj+u!z]6]!#ie+EX!zZ]_!#ie;!tu+8O2SEv!to6i!to+!%uY-2<O2SEx!uM<m!s\+yQ3\QEJ!ve1>O2SE!,hf9EU!s`&{!{m6a!#jt+EM!sx/:O2SE|!t^<!}@'SE}Q3qQE!+j$'p+02A!{V&?!#6[$@Q!'D|13H!$f}$2?!u2$!yR$!uz$!xN$!tL$p+02!|T$!#D2$f8f7f6f5f4f3f2f1p!#Cw/m!xg$!te$!z]$!w,$p+01hp+01gp!#DB:OO!t|;0!~=-3Q1b!%c?4p+01^!vc&^!#QB+_O2SE~!#Qr9]!sV&]!sV,`!#Qr>a!#Qr$F0!s6+!#Qr1p+02Bf0!tq&!#PI&!s8+!+aX$0O2SF1Q1b!%N=%0!u%&NQ24!u%$Q1CQ;Ap!#GG&]!%dz1!s_1]!s_,`!s_2\!s_2!%BR$0QF0!#mV%D=!#mL,F2O4!z8%!s$%i2b2m'!sc$bO2i2c3a7!s5%cO2i2d3a6!s5%dO2i2e3a5!s5%eO2i2f3a4!s5%fO2i2g3a3!s5%gO2i2h3a2!s5%hO2i2i3a1!s5%iO2i2j3a0!s5%jQE\Q!#70&!#6z~!#6z1HQ3!/i`$QEvQ!~u$!~h+EyQCQ!~M'!~@2E{QEL!}m%!}`+E}!#5L5\!#5L,Q!#5L\^!#5L;!#7K&!#7>'Eu!~t$X!u,%!#8b0Es!#465`!#<}&F3O2QE[O4Q!#9q'EqQ3NQE_!#3i-@!}k&>!}k%?Q!'q90!#3i+!#3dFp+026QF3!#3j4!#3e_p+01a!#3j$!t}7!#3jH!#3:5^O2SF4!#3j9\!sV&\Q!#457!w5+!#3`$!%E;&`!#3`6A!#3`3!s8+!#3V3!~u-^!~u,`p!~u6!s_1\!#477!s_$[!#3V:5Q!#3C2!#3=&!#36&!#3/&!#3$&!~y'!~r'!~k'!~d%QCE!~U^!~LSVQ!/w@%!|E8CQ!|E=EZ!|$5!~L5[!~L-_!~L]]!~L=!#3{53N!#3a%Q!#@S1Ey!~L6_!~L+6O2QE!#5P%!sW&wQ3dQEH!~L/?!|M&=!|M%>Q2Uf9!~L7!~GGp+025QF6QCE!~M3!~H`p+01`!~M%!t~7!~MI!}u,!~M+]O2SF7!~M:[!sV&[Q!~p8!w6+!~M%!%LM&_!~M7@!~M4@!~M<!}l-]!}l,_p!}l6!s_1[!#3-7!s_$Z!~M;8!~MjfU!~DU!~;SOQ!/~>%!|48CQ!|4=EI!{o5!~;5Z!~;-H!~;]!,5n<!#3j63d!#3P%Q!#N71!#Mz1!#>e&!~;'9!#M}%Q!#Vg'EiQ3YQEV!~;/>!|;&<!|;%=Q2Uf8!~;7!~6Gp+024QF9QCEf[!~;1!~6`p+01_!~;%!t~7!~;I!}c,!~;+\O2SF:!~;:Z!sV&ZQ!~^8!w6+!~;%;!s6+!~;6?!~;4?!~;<!}Z-\!}Z,^p!}Z6!s_1Z!~t8!s_$Y!~;;;!~;bQER!~4L!~'S]Q!06h%!{|8CQ!{|=EW!{_5!~'5Y!#^k&F<O2!{|+!~-W[!~-=!#3]53Y!#3C%Q!#U81!#J\1!#>G&!~-'=!#J_%!#_G+EMQ3mQEO!~-/=!|-&;!|-%<Q2Uf7!~-7!~%Gp+023QF=QCEfZQF<!~//!~&`p+01^!~/%!u#7!~/I!}W,!~/+[O2SF>!~/:!$9]&YQ!~R8!w7+!~/%!%\]&]!~/7>!~/4>!~/<!}N-[!}N,]p!}N6!s_1Y!~h8!s_$X!~/;?!~/ZfT!}~C!}uSKQ!0=C%!{k8CQ!{k=EP!{N5!}u5X!}u+@!#gi%!}u[Z!}u=!#3O53m!#32%!#4=+!sB&q!}u6\!}u+A!#J0%!#m1/3S!#m1%!}u'<!{t&:!{t%;Q2Uf6!}u7!}pGp+022QFAQCEfYQF@fX!}u,!}p`p+01]!}u%!u#7!}uI!}E,!}u+ZO2SFB!}u:X!sV&XQ!~@8!w7+!}u%!s6,!}u6=!}u4=!}u<!}<-Z!}<,\p!}<6!s_1X!~V8!s_$W!}u;C!}uRfS!}m:!}dSYQ!0J1%!{Z8CQ!{Z=!#uH6!}d5W!}d+DO2!{Z+!}dWY!}d=!#3>53S!~y&!#4++!sB&w!}d6[!}d+E!#IY%!#u:0i!#u:%!}d';!{c&9!{c%:Q2Uf5!}d7!}_Gp+021QFEQCEfXQFDfWfV!}d'!}_`p+01\!}d%!u#7!}dI!}4,!}d+YO2SFF!}d:W!sV&WQ!~/8!w7+!}d%G!s6+!}d6<!}d4<!}d<!}'-Y!}',[p!}'6!s_1W!~E8!s_$V!}d;G!}dJQE!#<L1!}TSSQ!0PE%!{J8CQ!{J=!#}A6!}T5!/5$&SFHO2!{J+!}TWX!#~v4F!-P^'!#3163i!$%S&!$%F1!#I&1!#=A&!}W'J!#I&%!$%H/3_!$%''!}W%!$=5&8!{V%9Q2Uf4!}W7!$:KKQFJQCEfWQFHfVfUQFI!}X%!}S`p+01[!}X%!u$7!}XI!}$,!}X+XO2SFK!}X:V!sV&VQFF!}X=Z!}X&L!s6+AAO2SFM!$OY&FN!}^';!}^4;!}^<!|}-X!|},Zp!|}6!s_1V!~?8!s_$U!}^;L!}^Bp+01g!}X$!}O4!$,R%!w[&7!w[%!$,Z2!y],!$@}KQElQCEfVQEjfUfTQEkp!y[hp+01Z!y`%!u'7!y`I!y0,!y`+WO2SFO!y`:!$aM&UQ!z'8!#=O'!y`%!$P5&Y!#8:6:!yZ4:!yZ<!xy-W!xy,Yp!xy6!s_1U!z;8!s_$T!yZ;P!yZ:!$^3'4JQEe!xx,!$FrKQE\QCEfUQERfTfSQETp!xshp+01Y!xx%!$;uBFQ!x{>!xK,!x{+V!uw$!xx7T!sS&TQ!yC8!#8s'!xx%R!s6+!$\2-FS!x{'9f2O3SFT!x~0!s;&UQ!$&A'2O2SFV!xR,2p!xR1V!xR,Xp!xR3SFWO7SFX!se2T!yr8!se$S!se1YO7SFZ!y?&2QFR!y?$SF[O2SF\O2SF]O2SF^O2SF_O2Q2bQ4JQFQ!$[u$FTQF_f4!s1$UQF^f3!s1$VQF]fC!s1$XQF\Q;YQFSfV!uQ&!uK%FWfNf6!&^s%!$=P$SF!,UX%!s9$!&Q%4!#HT&!&0a/Fa!&S\1p!#Kx$!~Q$b!sv,[!&Se0p!#bF$!&a_4Fc!&SkF2>O2SF!-8f$SF!&9t$IQFd!&Sn92@O2SFf!u68g!u&&!$8m$SFh!u&,!wA$i!u}3_!sm8jQ!&i],!|k$QO!&i`fF`Q!w%2FbQ!vC>FeQFgQFhQFjQ!&hp,!~R,O!&hst!y3$O2!&hv3!yK%;hO2SF!&~t%FL!$|-$FMQFk!sY$5p!wG&!yu%SFl!wG,W!zC5Y!wD8m!zC6!yu%SFnQFi!z93_!z98!,SR?!yU&SF!,SR&Ff!z+;BO!&hr7Fq!th&!yX%SFr!u`,_!u`5a!sj8sp-0!&hu>!,R,'!,Qg+!,Rw$TO2SFtQ!,Rg$!,Qg$Fu!s[&!s/+!,Rk=<0O!%Yt$Fv!sJ&FtQ!,R]-Fw!st'!s/4!tc6z!tl1SO2!tH:=O2O3!u,&!t;+!u-3Fu!,SKO!s+%<6f6!,SG,2Q<5!,SN,<4f3!sD,O4!+szY!,RgOOO2SFx!&]j'Q!,NGu!,Ox';LO3SFyQ6F!tL'5O2SFz!,PfMFz!,Rd,;O3SF{O3SF|!,J:/!u=y!u/&!,P^'F}!u#G!,Te-FxO3SF~O3SG0!u#~!u#'!t3%!v}J!va%!,u$,Q!,Omd!tI,!&qUL!+|MQ!,RVD!{C+Q!,R;G!,Sf\!,RR'!,Sf99O6O!&tyN!,XBW!tY$!}#+A7!'=T,!}YH!&j:$!%/S$!,SI5O8SG1!&v>pi2k4__p!#Eu$k!#9a<!,SD+!&A<$!,R4'3!,Re$G2!&\5$!s:$6Q@}!,RH$!sP/4!sP&3!&vg/<IO2!sz5@~O2!&ZE$!s7$8!,SA'O2!&vo%9O2QA0Q1!#EH$!&a_%:O2SG4!&E$$bQG4!1V0$!sV$!sA$5!&lH/!-@b%f!'^e$G!&qx&Kf;Q2!$pB$!tL%;!wX$QG6!#=32!#=9%G7!s;5!s+8!&xCI!s+$k!&xI'd!&dD$G8!s6&c!&cG$G9!#Cm'cp!#OZ&e!&x\$bf!+Rz$p!%LG&Mp!%Le&Sp!$oK&Xp+01\OA!#DKe!&xv&FNQ!#C~$!&x[3;FQFZQF[!#Ka0Tp!#fq$YfOf6!#Fx`!#HZ+_p!&T%$!uNf!#HZib!te+L!#HZxX!#HZ9V!#HZ$G:!#HZ3G!&tk&QFlQ!#Gt1FnQ!#G@=FpQFqQFrQ!#EpL!#Do';z!#Do/G;!sP&!s/>!#Dx8!#FR,G<!sY'!s/8!#DSM!#D&%!#DF7!,pZ$!#DA~!,kZ-!#?vY!#AJKF{O3SG=!#C=~!#C=/!,it+!tnF<9Q!#C+$>!#C+~!#C+&>Q!,riL!vP%!,tg,!#B8e!#CND!v[,!sr'!#>Cr!#>;L!#=i-G!-990!#>13G3!&q_$!sF$7!#>#78!#>#$!'6a-!sM$8!sM$<MQG5Q!#<L{G8Q!#<2$bp!#<26a!#<2~!#<2@!#7V$!#<22fB!#tY&!s$9!%/n~!%/nnQEeOReO4OBi2l3sf!'[|$li2m4Heqm!s4$mi2n2m!/>Q$ni2o4WM0!#=g$oi2p4MU!s4&pi2q3dW!vb%qi2r3MU!#<P$r!s9's3dS!w0%si2t9diet_hull!s9$ti2u3dHd!s3$ui2v3dH!s@%vi2w3dHa!s3$w!sf%!sY%!sR%!sK%!sD%i2x2CH!s2$xi2y3MI!tl%yi2z2H!x[%zO!s-%l!s-;!s+$!u+%o!s+$pi2{4CSL!sr%{i2|4CSL!/C5$|i2}3HC!sA%}i2~3PC!#I:$~i303WM!s3$30i313MU!s3%!&jl$yi322c5!s8$2i332c4!s2$3i342c!sP%4i352m!s2%5OcQ@W!%o2-KQ1KQ@_!'sS'!sB-?Qg03SCSG?!'z&+!'9Q3!/E&VE!#7F'!/Dz9:O!/Do'G@O3O6Q?Sg03SlSGAfm!'t95@KQ!'s\1!-|q$8^O2SGBQ5nQ9a!0ka&L!s@,C!#`-1GDQ!-|g-8^!-|b3GEQ!-|b-!sh0!sF$F!'Z};1!,2ea!,R5]O!->=/35O!->=+O7SGG!,3fI1bQ;7!&p&$GC!#M~$H!#7X-f0fzfnO!'hJqO2O6OBOB!}&C!s-,!s83i363PC!|{$36i374CPV!s4%7i383HC!|\$38i393WM!s3%9i3:3MU!s3%:i3;3MI!s3%;i3<2b!}'%<i3=2b!}'%=i3>2b!|w%>i3?2m!sV%?OeQ:n!}'1:{!||39NQG?!/5e+Q!{_&9HQGAfYQ:JQ!/-&1:LQ!/,M1GBQGDQGEQ!zC2!-`],!zCY!0=+,!yBI6[Q!y04ffY!y0{!s4$!xvF!s8,Q55g03UDSGIfTQ5iQ5k!#nB0tQ!0yV'7kO2SGJ!/19+7k!#W/&!#3S%!sH%K!#3S2L!#3S/7k!#3S4M!#3S0K!#3S2N!#Nw;7tQ7uQ7vQ!0BHZ!#3_EN!#3_PA!#3Z/O!#3ZL!0qR&GK!#3Z$P!yP2afU!yPy!s2$!y4+Q2XQGIfQQ5hfP!#\,%JQ1IfP!'^d1R!#r95!'Pk2V!'Pk-V!'Pk1X!'Pk6GJQGLQGMQ!xd>62Q64!-l=%!~$dO!~$K!wV0Q6^!sJ$!wQxi3@3RA!#6A$@i3A3CSL!s3$Ai3B2PW!s2$Bi3C3PFR!s3$Ci3D2PC!s2$Di3E2H!sK%Ei3F3H!sK&Fi3G2H!sK%Gi3H3SPD!s3$Hi3I3SH!s3%Ii3J3H!s@&Ji3K3PPH!s3$Ki3L3PP!tf%Li3M3PP!}z$3Mi3N3PH!sM%Ni3O3P!'-s$3Oi3P3P!'-d$3Pi3Q3CPV!s3$Qi3R3C!tC&Ri3S3HS!tv%Si3T3CHS!s3$Ti3U3W!s@&Ui3V3CW!s@%Vi3W2S8!s2$Wi3X2S!tN%Xi3Y2!sW&Yi3Z2MI!s2$Zi3[3jsl!s3$[i3\2fp!s2$\i3]2fh!s2$]i3^2p!s>%^i3_2p!s>%_i3`2hs!s2$`i3a2w!s2%ai3b1!s1%bi3c2t6!s2$ci3d2t!#;c$di3e2t!#;c$ei3f2t3!s2$fi3g3s!';@$3gi3h3s!';@$3hi3i2s!z=$3ii3j2s!u\%ji3k2s7!s2$ki3l2s!t<%li3m2s!t<%mi3n2s!t<%ni3o2s!t<%oi3p2s!w[%pi3q2a!sn%qi3r2a!sn%ri3s2a!sn%si3t2a!sn%ti3u2a!sn%ui3v2a!sn%vi3w2a!u7%wi3x2s!s2%xi3y2s!uB%yi3z2t!sV%zi3{2t!sJ%{i3|2t!sJ%|i3}2t!w;%}i3~2g!s2%~i402s!s2$40i412ra!s2$1i422fc!s2$2i431F!s1$3i441m!s1$4o").
Qed.
