(*         (Part D, unit E, E7.5,           ): raw walks of deflateParams on the UBSan image, in ZdReset2RawU's style
   (memory cells only, struct fields as AddrU.o_<struct>__<field>). deflateParams has a 64-byte frame (ra, s0 .. s5),
   may call deflate(strm, Z_BLOCK) (left to the caller: ZdParamsU's Section hypothesis ZD_BLOCK), and on a level switch
   from 0 with matches calls slide_hash or clears the hash with memset (F_memset). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateLz DeflateParams.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdSmallRawU ZdResetRawU ZdReset2RawU ZdCellsU ZdFrameU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdParamsRawU () := KReplay.lz_vm "#%/#I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8ro_cellsC:!slU4D17b2DU5DUImg5psegs!vT>Z!v/I1K!v/;4list02I!ugZ5Cells4cell00K!skf5!tx<3nat!ud/!sE71C;!w9]2Zd<ZdReset2RawU=cfg_tab_bytes!v`B1!z125Logic3and!yd]!v6%8!yb$_wf!sm[3Mem8!u:$_at!tZa;!tZ%!ss$C56Stdlib6ZArith6BinInt1Z2le!zp@1!s`<3add!sC=mul!yxg1C!#4V?7Z_to_bv!y`eParamsRawU8cfg_fptrC!y;76eq_indI!ywA0C!{`<appC4!vT&5Lists4List9app_nil_rK!zZ<1!t`87and!ta6!sC%4True!#7q-!sB4!s{98!u]%_r!{-_3le8!ub+9micromega;ZifyClasses;rew_iff_rev!u782eq00!y}<6of_nat!sF=to!sF@3max!tpB5mkrel!vC9!u/%fl!siB6mkapp2K!uV;1!sfB3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!#7:?0!t6?@!w4%_!vs%_eq!vv<8max_spec!xB9or!xB>2ltI!tS5:ZM!uJ,!sW$!zK$00K!sRM3!sR6=Ring!sU+5Psatz02!s{N2!s{K6!s{N1!s{K4!sO67EnvRing3Pol!#?3-!#8+5!v076VarMap1t!sDB2!sD@1I!sD?!w|75Tauto8GFormula08I!uzC7!sQ'!zt7!su%5eK!#7T?uni!t\?4kind!wT8!t|36!sJF5!sJF3!sJF4K!v8L1!y6>5PExpr!{#F3Op2!spG3!sIE5!sIE!#F}=!wt$1!t~I3!sm<!#Ju&2!yL<8B!v^&!sH6!}i-CZ!sT$Checker_sou!z%?bool!#<x3!sF31!t@A=!t@0!sR6!|q&4find!#AKn9ten_cases!#;P+!#@L$7ListDef6firstn!sE;5skipnK!#Q+C!#CwAD!#Cw%_obligation_1!u_oA!#HJ$eq_unsigned!uH;3map!t{A;bv!sl,!trn@!#J>&_slice_!#=j25Peano2le!#E^33Nat!#I-64Znat5Nat2Z6inj_le!sH+5!sG$8!sy$Na!shG7inj_add!#G&;6length!#J>f3!#PRn8cfg_good!s{tlazy!s{tnice!s{o9cfg_chain!#6`C!#?d%5!sOK7!#Jea2C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t:_7mem_inv!#JP<pow!#K5<modulo!{?g2!u<W2E16MemRel5!#]j$!v$^5wr!#W$]!#_B%w_!tV`8PropExec6v_andi!#6m@9bv_!#6k%!wg;4land!t\[7ZBridgeBinr64!#8$'_lit!syc6zr!sm$!|]59SatDivModCZ_mod_nonneg!s,&!u_<>pow_pos!sNC:pow!sJ&!#BxD7!#BXH5!#ZRAbv_wrap!~1A3Sem5alu64K!sN@5Instr5aluop0:!#3,H4sext!zRd8alu!zT%!sp[StepFast;sf_evt_step!#>fn:slide_pos!#b$\Frame3mkR!vNd7seg_rom!x>Hinstr08!tC[6MState2MSK!y$Itree02!sSO1!#J~C1!zL;?!s<2>!t,$!sE+:fetch_word!#JLA2!t0Z8is_ecall!#Kt<prod00I!wrM!#LH=!sr$1!}RBDecodeC:d!s-$_any!|fd8sf_congTK!vEY>machine_result01I!snY=!sn'state00!{hN5!sRG;branch_cond02!#HE;4negb!#5xH6bv_eqb!wHl1!#8;D2w0!#9-@6bv_add!tbd<sf_!vO&pc!#@n[Exec3evt!#g?79False_in!#p/=!v}^!#>t&;zr_lan!#?h$!tV75proj!#VQ+4Bool!s'$=negb_true_iff!sb83no!#jV<7eqb_neq!#{{V2DU2Sp6USpTac:land7_mod8!tu6>!tu$f!vk%ff!#HF<eqb_eq!#E=gddi!#6TY=ov_read!#vp%!#9BHzext!{^A:bv_extract!#fJ=N!#9eL6BvBase@le!tx%_to_word!#JL^4zx32!#?K[Cells6c!vV%!tT^3le4!sf_@zext!w3'_!ss^4Step@!$,1&!y+%!#}eb7cell!sld5csize!#zy;sym!v__2wa!vQ`=wa_of_!#}l&!tt78eq_tran!$$a<9add_assoc!tZ`D!#OG'!#bR&!#9t^!#3i&9b_add!#KG_!#:g-load_goal!#?:M6!sRHmsize03!ttd?sf_install!t|$I!#>HC4cor!#A\C!sO,1!#6hH9bvmap_se!w?e7s!#~5%!|8^8!x$$!#R=J!wS%4!#;#fslli!#<7<shiftl!#SyM3!tbd8alu!td$!{%N9!tDd5!~,`4!xy$!#3#6_r!v[N1!u=d7alu_add!vZN:!#JqS5!#JSLltu!#Fq<ltb!z8=ltb_lt!$+^75False!$1}>ltb_ge!|,i!u8?b2z!t3[!#I'&:!t2%_!sq^!#X+%6w0_lit!z-N5!}cktu!zxe!u~$iu!vnc;!sn&!vo_!#=4+!uU&iu!#3gfxor!#hX=xor!urc6zr_b2z!xpN6!#3xhxor!#3LS1!z;iadd!#:^<7div_mo!#S}=di!#r:<=mod_pos_bou!#Ti=!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!yD4on!$HR=9land_!sI$!$FFnsh_loop!w~\!#gb$:munch!#Af_!so&wmono!so%!$&'n!#jC$!#Ng$none!tta5!ue$!sjb!u`$!u[o4slid!tcaB!#R+'transpor!#Q@a:!st%siz!w9b=disjoint_from!vUo<!tq$2_!xB%!#@%67f_equal!#4@<ad!~=$!}Pw2!vVa?wr_at!x=f!y6&w!y63!$?qE!#3ca;!#3c$!#Uf$!sp`<!sp%weaken!sqa7outsid!#Y[9or_in!}Bb6sub_fp!vZb!#6N$!vZ`!#@|-lu!$&~Econca!#|jd5b_lu!#P?N!#w2Z8store_ok!sfZ<write_to_mem!#ewQ=Z_to_!#e|&!$%eElow32C3!wJ%7tac!tP$!#4P%_hel!yH\!#^O$!~@+!v3'!$2?b>!so%!#hT$4'!y,\!#Z7&=sf!tj&!#^QQ7!tId@!#]},!tQ$!v7a!w1+!#E:$!w}`!$:1%!v8&!#k+`!sx$A!xw4!ucj!|;$!#5+[!$j_+_up!#o4\TacA!uN%lb_of!wHa!st-u!sti5dfact!sh_?!xw&tx_intr!$?U[3Tac4ib!#OA^!uG$ib!yX^3Tac9!uG+!sl_6wds_okI!uA_wdesc!$ur\!sj-!vq`>!#@[%rite_w!#?Sa!#>f%!}R%!$'$Dnd!sKEnot!$+?F!uz\!#^_&ret!$'j]!sl&;!sl%_fol!#7/`@!#gM&lit_self!uUcw1!#a6K!#;,$!#zn\Exec8evt_done!$nG9x!${^92ex00!$+Xc=ptr_guard!#_>??!#o$$_mul_pow2!#N6n;zx32_smallP".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the entry: the frame, the state checks *)

(** on an accepted status, the walk reaches + 0xa4 (li a3,-1) with the frame stored and nothing else written *)
Lemma dp_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m0 : mem) (j : list byte) (a3' a4' a5' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -64) ->
     rw_cells psegs m0 (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2
                a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0xa4))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateParams) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 64%nat ST.
  (* addi sp ; seven sd ; mv s1,a0 ; li a0,-2 *)
  do 10 zstep.
  (* beqz strm ; andi ; bnez (trap) ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; andi ; bnez ; ld strm ; beq *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_t B6. try clear B6.
  (* + 0x80: lw status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a3' a4' a5' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2
                 a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0xa4))) fc None M0 (seg_rom psegs)))
      by (intros a3' a4' a5'; eapply K; eassumption)
  end.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range, then li 42 ; beq *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* FINISH 666: out of range, not 42, li 666 ; bne (not taken) ; j *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(** the epilogue at + 0x5c: the six callee-saved registers and ra back from the frame, a0 returned *)
Lemma dp_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     ra' s0' s1' s2' s3' s4' s5' : word) (lo : Z) (j : list byte),
  stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x5c))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros ST LOSP FR. pose proof (proj1 ST) as LO0.
  do 9 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** configuration_table: the row of a level, as the walk reads it *)

(** the block function a row names (deflate.c: stored for level 0, fast for 1 .. 3, slow for 4 .. 9) *)
Definition cfg_fptr (l : Z) : Z :=
  if l =? 0 then AddrU.f_deflate_stored else if l <=? 3 then AddrU.f_deflate_fast else AddrU.f_deflate_slow.

Lemma cfg_fptr_range : forall l, 0 < cfg_fptr l < 2^63.
Proof. intros l. unfold cfg_fptr. destruct (l =? 0); [|destruct (l <=? 3)]; lia. Qed.

(** two rows name the same block function iff the levels are in the same class (DeflateParams.cfg_func) *)
Lemma cfg_fptr_eq : forall l1 l2, cfg_fptr l1 = cfg_fptr l2 <-> DeflateParams.cfg_func l1 = DeflateParams.cfg_func l2.
Proof.
  intros l1 l2. unfold cfg_fptr, DeflateParams.cfg_func.
  destruct (l1 =? 0), (l2 =? 0); [| | |destruct (l1 <=? 3), (l2 <=? 3)]; try destruct (l1 <=? 3); try destruct (l2 <=? 3);
    split; intros H; first [reflexivity | discriminate H | lia].
Qed.

Lemma bytes_at_slice_p : forall m a bs off k,
  bytes_at psegs m a bs -> (off + k <= length bs)%nat ->
  bytes_at psegs m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

(** byte lists equal by their values (the image's bytes and Z_to_bv's carry different well-formedness proofs) *)
Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map (@bv_unsigned 8) l1 = map (@bv_unsigned 8) l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab | apply IH; exact Hl].
Qed.

(** the walker's form of an unsigned compare of a non-negative int (land_neg64, ZdResetRawU, for a negative one) *)
Lemma land_pos64 : forall w, 0 <= w < 2^64 -> Z.land w 18446744073709551615 = w.
Proof. intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** refute a zified unsigned compare of an int argument, whatever form the walker left it in *)
Local Ltac uland K :=
  first [ lia | rewrite land_pos64 in K by lia; lia | rewrite land_neg64 in K by lia; lia
        | match type of K with context [Z.land ?w 18446744073709551615] =>
            destruct (Z_lt_le_dec w 0); [rewrite land_neg64 in K by lia | rewrite land_pos64 in K by lia]; lia end ].
Local Ltac ubt K := br_t_by K ltac:(uland K).
Local Ltac ubf K := br_f_by K ltac:(uland K).

Lemma zx32_smallP : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma zx16_smallP : forall v, 0 <= v < 2^16 -> zx16 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx16. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** the signed compares of UBSan's long overflow checks (`sgtz` / `slt` / `slti`), on literals in range *)
Lemma lts_litP : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit_wrap.
  destruct (Z.ltb_spec (a mod 2^64) (2^63)); destruct (Z.ltb_spec (b mod 2^64) (2^63));
  apply eq_true_iff_eq; rewrite !Z.ltb_lt; Z.div_mod_to_equations; lia.
Qed.

Lemma v_slt_lit : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 ->
  v_slt (Z_to_bv 64 a) (Z_to_bv 64 b) = if a <? b then Z_to_bv 64 1 else Z_to_bv 64 0.
Proof. intros a b Ha Hb. unfold v_slt, c_lts. rewrite lts_litP by lia. reflexivity. Qed.

Lemma z2bv_eqm : forall a b, (exists q, a = b + q * 2^64) -> Z_to_bv 64 a = Z_to_bv 64 b.
Proof.
  intros a b [q ->]. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). rewrite Z.mod_add by lia. reflexivity.
Qed.

(** `ss - bs` (strstart a uInt, block_start a long): the trap `(bs > 0) != (ss - bs < ss)` is not taken *)
Lemma sub_trap_ok : forall ss bs, -2^63 <= bs < 2^63 -> 0 <= ss < 2^32 -> ss - bs < 2^63 ->
  bv_eqb (v_slt (Z_to_bv 64 0) (Z_to_bv 64 bs)) (v_slt (Z_to_bv 64 (ss + - bv_unsigned (Z_to_bv 64 bs))) (Z_to_bv 64 ss)) = true.
Proof.
  intros ss bs Hb Hs Hd.
  replace (Z_to_bv 64 (ss + - bv_unsigned (Z_to_bv 64 bs))) with (Z_to_bv 64 (ss - bs)).
  2: { rewrite unsigned_lit_wrap. apply z2bv_eqm. exists (- (bs / 2^64)). pose proof (Z.div_mod bs (2^64) ltac:(lia)). lia. }
  rewrite !v_slt_lit by lia.
  destruct (Z.ltb_spec 0 bs), (Z.ltb_spec (ss - bs) ss); first [ exfalso; lia | apply bv_eqb_refl ].
Qed.

Lemma sub_bs_eq : forall ss bs, Z_to_bv 64 (ss + - bv_unsigned (Z_to_bv 64 bs)) = Z_to_bv 64 (ss - bs).
Proof.
  intros ss bs. rewrite unsigned_lit_wrap. apply z2bv_eqm. exists (bs / 2^64).
  pose proof (Z.div_mod bs (2^64) ltac:(lia)). lia.
Qed.

Lemma sub_bs_la_eq : forall ss bs la, Z_to_bv 64 (ss + - bv_unsigned (Z_to_bv 64 bs) + la) = Z_to_bv 64 (ss - bs + la).
Proof.
  intros ss bs la. rewrite unsigned_lit_wrap. apply z2bv_eqm. exists (bs / 2^64).
  pose proof (Z.div_mod bs (2^64) ltac:(lia)). lia.
Qed.

(** `(ss - bs) + la` (lookahead a uInt): the trap `(la < 0) != (sum < ss - bs)` is not taken *)
Lemma add_trap_ok : forall ss bs la, -2^63 <= bs < 2^63 -> 0 <= ss < 2^32 -> 0 <= la < 2^32 -> ss - bs + la < 2^63 ->
  bv_eqb (v_slti (Z_to_bv 64 la) 0) (v_slt (Z_to_bv 64 (ss - bs + la)) (Z_to_bv 64 (ss - bs))) = true.
Proof.
  intros ss bs la Hb Hs Hl Hd. rewrite v_slt_lit by lia.
  unfold v_slti, zsig. rewrite zb_signed, unsigned_lit by lia.
  destruct (Z.ltb_spec la (2^63)); [|lia]. destruct (Z.ltb_spec la 0); [lia|].
  destruct (Z.ltb_spec (ss - bs + la) (ss - bs)); [lia|]. apply bv_eqb_refl.
Qed.

Lemma ten_cases : forall l, 0 <= l <= 9 ->
  l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9.
Proof. intros l H. lia. Qed.

(** the row's function pointer, at the address the walk computes ([table + level * 16 + 8]) *)
Lemma cfg_fptr_cell : forall (m : mem) l, ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] -> 0 <= l <= 9 ->
  ro_cells psegs m (AddrU.d_configuration_table + l * 16 + 8) [C8 (Z_to_bv 64 (cfg_fptr l))].
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsRawU ()) [] "#$`{p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003;S1=g004AS1>f1g005IS1?!tF25gS1@Q!s%&2Q!s202!s8'!s+%!tm&AO1!s$AS1Bg006LS1Cg006lS1Dg0081g0096S1EQ!s%~!s%~!s%~!s%~!s%~!s%8g009US1F!xw%G!y-1HO1!s$~!s$~!s$~!s$@S1Ig00:4S1JO2g00;NS1KQ1DO1O3S1LO4g00;nS1Mg00<IS1NQ1LO1S1Og00=PS1PQ1>f2Q!}G$>US1Q!sF&RO4Q!s[$?_S1Sg00@;S1Tf2O2S1UQ1Sf2Q1?!~S$4O1S1VO1S1WO2S1XO2Q1=Q1>f4g00@YS1YQ1Y!t/%A6S1Zf3!s`$6O1S1[O2O!so%5O1S1\O2S1]Q1CQ!~o$ASS1^g00BXS1_Q19g00C>S1`f3O1O2O1Q!u`+O4!#53$f0Q1OQ!uK%5Q1BQ!u>&Q1SQ1Tf5O2Q1Sf5Q1WO2!vM$DSS1ag00DoS1bQ1;O1S1cg00EOS1dQ1;Q1J!t4$!s?$eO3Q1c!t,&8Q1Bf0O4i201lpB0120f1Q1Jg00ElS1f!sc%O2O6!sW&7!t^$J!wX$FJS1gQ1N!ua%Q1^Q!uW$Q1`f7O1O2S1h!uU/S1iO1S1j!tI,!vr&Q1Zf7Q1[O2S1kO2Q!v`%lQ1QQ1iO1O4S1mg00Fe!uw&7O2S1nQ1Sf7!uz$!xQ%GBS1oQ1oO2Q!sC%8!sC&gQ!s>$g00G^S1pQ1pO4i212H0!ug$1i221H!s1$2f1O5Q1jeg00H:S1qQ!ve$HXS1rQ1hO1S1s!vZ,9!u708!u7&t!u7+uf0O4!vr%g00IXS1vg00JCS1wQ1<!ye+J]S1xg00K=S1y!s<$k!sg&zO1S1{O1S1|O2S1}Q1lO3S1~Q!sg1K]S20Q1TQ1zO2S21O2S22!sR$g00L:S23!sT$<!s]%O1Q1<f0i231x!tk$3!s>-Q1<g00L_!s9%f1f0O3O1i241y!sR$4!sX'}Q22g00M=S24!t+'!s%/Y!t3$!sT'!s19Y!t?+McS25!s1%N=!s<+N`Q1Y!tR$2O4O2i251m!sb$5i261n!s1$6!wD$BQ!se$Q1BO2Q1|Q21g00ODS26g00OiS27!ti-x!s%$!ta827!so'xf0O1O2!sI'{Q21Q26Q1<Q!sr,y!sl0x!sC$0Q1Tf0!s_'S28g00PHS29Q1zQ1z!t,'zO2O<O<OBQ1lQ1l!s='lO2O<g00Q5S2:!x@'g00QWS2;!{L%R1S2<!sA'!xw&21Q1zO3!{o$!|1$zQ1T!sD0TO3O2O2!tn%!w@$t!yz%2=O2Q1<p-0!s%%!uR'Cg00RMS2>g00S9S2?g00SeS2@!sD$GO2S2Ag00TNS2Bg00U:S2C!t;$!sG%FO2S2DQ2A!zB$UcS2EO2S2!s=$GQ1CQ2>Q!s/,BQ!sc$g00VO!s-%W8!s-&Y!#Bm$2!sq$Q2DO3Q2EO2Q1KQ2>O1O3O3O3Q1b!s4$g00X7!s_%XUQ1<f2O2f1g00Y3!{G$O4S2Hg00YQS2I!s8$g00YoS2Jg00ZSS2K!s;'[>S2Lg00[]S2MQ2Mg00\=S2Ng00\]S2OQ!sQ&Q2LQ!sG$Q!sB$]AS2P!sB;eS2Q!sB7f4O6g00^IS2R!sb:^mS2S!uO%_XS2T!w&$3O2S2Ug00`;S2Vg00`bS2W!sL%aE!wS$!sO%2!vb&S2Xg00ahS2!}0%[O2O3S2ZQ!s6&!x~$[O3S2\O4g00bKS2]O7O7S2^Q!uN9Q!u%9Q!t|$Q2\g00bkS2_!t1'TO2S2`O4Q2]O7Q!v-:5O6S2aO7O7g00cRS2bQ2MO1Q2J!t:9!thW`Q2_Q2X!tXB6O6S2cO7Q!tQ+!s{@W!s+$!u`%BO2S2dQ2UO3Q2V!sB'!s+%dQ2ZO3Q2[O3!tO&O8O8g00d4!t,,NO2S2eg00dVf0f2Q25g00eHS2fg00ehS2g!~@%!s6$fHf0f!~?$gO3dg00g!#7<$Tf1O3O4S2hi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#5+$;i2<4__p!sB%<i2=4__p!sB%=i2>4__p3!s4$>!#3]22;Q1Mf!#4G%f0Q1YQ1Zf1!zI$!z>&iO!{>$j!#4y%2i!yK$f!#4m$1MQ1U!#A6$!#;H+!un$1]O3!#As$!s++12:!s+$;!s+$<!s+$=!s+$>f0Q1Sf:!#>^%!#;1$Q1TO3Q!#6Z%!tf$:!tf/kO2f:f1f2f4O7i2?7__arith!vM$?i2@2z0!s2$@!s+$1O4Q1~Q1a!tu+Q1xQ1yQ2=O1S2lO1O2!sA$PQ1>f:f0Q1r!#At+9!#DH$S2mO4i2A1z!vm$Ag00gSf8!xW%;!u/&8!u/&!s6-?!~O%!s;4!~g&1S2n!sC5!#RW'2o!sC54O1S2p!s[8!s{,qO1S2r!sK5AO1S2s!sc8!tC,tO1S2u!sK2\O3!s3,W!#:b$!s$1!sU,9!u~29!u~79Q!uq19Q!ud19Q!u\19Q!uG19Q!u?19Q!u&19!u&/9!u&8!sC$cg00hiS2vQ1;Q1Hg00iHS2w!s4$yQ2kO1S2xQ1CQ1;g00ifS2yQ1:Q1Tg00jIS2z!s4%!#7g${!sO%Q!s/c!t1%!#Y//Q1@Q2t!wh%|!#Nk'2}Q!tP%2}O2O3!sf4!#Y@&!sY/~!sY'~!sY83O1!sG&!w|'2O3S30!u?]2p!t@'p!sr%1!sN3!s85!t^&\!tY'\!s`%2!s`L?!#\;,@Q1VO1S33!u{+34!t#&34!t#%5!vY62q!sR%6!sR'6!sR%7!uT1n!uT'n!sE%8!vHW!u>;2r!t+'r!wt/!uc2[!vE'!#?/$39!t,4!vW5!uh'!uE+!u/rs!u/'s!u/>?Q17O1S3:!w%':!u7%;!t54;!u7~!u72!s869!s8E!uH,8O1S3<!uH'<!uH%=!sM333O1S3>!sM'>!sM%?!uBa2!u0F!vzG!t|'!t^~!t^'!}f08!}$%@!v4'@!v4%A!sm4A!u%~!u%3;!tLE!sA,0!t^s!tLF!t$+!#7L4!{2+!t^~!tL4!t^?9!t^me!#Q&$!s$~!s$~!s$~!s$LS3BO3O3!#Fo/:!#Fo$O3f0!#As%:!#CU$1q!#L6$!s+$!#d/&0O2Q1Sf0!#d/%!#B0$Q!#B'&Q!#A~+iO1Q!t<61!t<'i2B2HlpB112BpB0120S3C!t6+!#Y;%!s1%WO2S3DO2g00k<S3E!t=61YQ1Z!sS$!#JU&!tM+S3F!tP/Q1T!#IX%3GQ25Q1b!#O[$1!#Y:$}!s/'~!s/&!#AX&!s4&T!s/I!#PX$!w?/H!s1&!vQ%b!#X<&lZS3I!u;$<g00m6Q1:O1S3JQ3FO4Q!sA'Q3JQ3GO4O3dO!#OF$Bf;f0f5O7!s4$2f0O1!#G1+:!#HN6:!#HN1:!#HN1:!#HN1:!#HN1:!#HN1:!#HN1:!#HN-:!#HN8!sS+;!tp7;!tp2;!tp2;!tp2;!tp2;!tp2;!tp2;!tp/;!tp6!sA$c!yu;f<!#QK,3K!{F9<!|\4<!ua-!|a&!yi&!{V0!#HI&!s6$!z2'!|r%!{X?!sP'!{]6L!{]1!t/&!{b&M!{b534!s/'6!{k'nQ3HO3S3N!zy%S3O!uK$!s]&!z\0L!zm3M!zm1=f0f7!zm9<!xf2<!xf2<!xf2<!xf2<!xf2<!xf2<!xf/<!xf7!sQ+=!tY2=!tY2=!tY2=!tY2=!tY2=!tY2=!tY/=!tY4!s?$!z?=>!xV6!z<0>!z<4>!uG%!z7%2n!z202n!z,%2n!z$F2n!y{8P!y{02n!yv'QQ!yB>P!yB3Q!yB1?f0f9!yB9>!wW2>!wW2>!wW2>!wW2>!wW2>!wW/>!wW5!sO+?!tG2?!tG2?!tG2?!tG2?!tG2?!tG/?!tG2!s=$!xv=@!xvC@!xv4@!u5%!xv&o!xv1o!xv&o!xvGo!xv8R!xv1o!xv'S!xv?R!xv3S!xv1Af0f;!xv9@!wE2@!wE2@!wE2@!wE2@!wE/@!wE3!sM+A!t52A!t52A!t52A!t52A!t5/A!t50!xRBB!xRCB!xR4B!t{%!xR&p!xR1p!xR&p!xRGp!xR8T!xR1p!xR'U!#9B5<!s/'>Q!#94+V!xx<T!xx3U!xx1Cf0f=!xx9B!wY2B!wY2B!wY2B!wY/B!wY1!sK+C!s{2C!s{2C!s{2C!s{/C!s{-!xTBD!xTCD!xT4D!ti%!xT&r!xT1r!xT&r!xTGr!xT8W!xT1r!xT'XQ!x->W!x-3X!x-1Ef0f?!x-9D!vy2D!vy2D!vy/D!vy/!sI+E!si2E!si2E!si/E!si+!wbBF!wbCF!wb4F!tW%!wb&s!wb1s!wb&s!wbGs!wb8Y!wb1s!wb'Z!wb?Y!wb3Z!wb1Gf0fA!wb9F!vg2F!vg/F!vg,!sG+G!sW2G!sW/G!sW&!w>BH!w>CH!w>4H!tE%!w>&u!w>1u!w>&u!w>Gu!w>8[!w>1u!w>'\!w>?[!w>3\!w>1If0fC!w>9H!vU/H!vU'!sE+I!sE/I!sE$!vrBJ!vrCJ!vr4J!t3&!#Ky$\!#Kt0\!vr%1\!vrF1\!vr8]!#Ke0\!vr'^!vr?]!vr3^!vr1Kf0fE!vr0!uC+W!uC,W!uC&3D!u;$W!u;GW!u;8_!u;1W!u;'`!u;?_!u;3`!u;Bn2001000010211000!s'$!sF~!sF51!sF~!sFZi2C1opB212C!{d92l!{P78!{P'Q1a!|A?9!x_,S3aO1S3b!su+!$?,&;!sR$BQ1xQ2xO1O2!$>u/m`f:Q1BQ3BQ3bQ1Hf2Q1vg00o=S3cg00oW!s>%O2S3dQ1I!|b&Y!$89%3aO2S3e!tP&f!#u8,!s%'!#t^$!#u:+gO2Q!$;Q$1<Q3cQ1xQ1Sg00onQ3dQ3fQ24Q27!s%&!$+E$1<g010P!$<I&xQ1Yg0110Q3bQ3e!$;~C28Q29Q3aQ3a!$;O%3aO2O<Q1HQ1\!$;b&\O2OBQ1IQ3g!sL'g!sL$!$;p$3a!#53%M!$+2%!s7$!}o$Q3eQ3aO!$;f+3a!$;f-3e!$;f22kO!$;[8Q2>Q2?!$:L$Q2A!$:-%FO!$:-,!$:&&Q2HQ!$9[%!$4g;!$9=7Q!$6k=a!$4/AUQ2VQ!$6^'O7!$4h-!$6;Pc!t8BXQ!$7{+WO2!t@+!$6$OUQ2[O3!sp,!x?$!$5g+Q2eQ2!$0o$7!$4S$!$4J$!yP$:!s+$;!s+$<!s+$=!s+$!$3z62jQ1Mf!#;2&0!x],1Mf5Q!$OR$SQ1Yf!}`%!tV$!$3SQQ1Tf<!sn%3K!yt%!zE&KO2f<f1f2f6O!u=%?!$3-13cQ3dg011SQ1;Q3BO2O2eO7Q2mf0O6!sM$2Q1u!s3/!$O;$sQ!$O3$!$Nd$s!$Nd$meO4i2D2BA!sS$D!v4$!#j<$Di2E2_!$LY$E!$H#$n21!#5l&12!s/$!#62&!#40$!s+$5o").
Qed.

(** the row's four u16 (good, lazy, nice, chain), at [table + level * 16] *)
Lemma cfg_row_cell : forall (m : mem) l, ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] -> 0 <= l <= 9 ->
  ro_cells psegs m (AddrU.d_configuration_table + l * 16)
    [C2 (Z_to_bv 64 (cfg_good l)); C2 (Z_to_bv 64 (cfg_lazy l)); C2 (Z_to_bv 64 (cfg_nice l)); C2 (Z_to_bv 64 (cfg_chain l))].
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsRawU ()) [] "#%%=p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003;S1=g004AS1>f1g005IS1?!tF25gS1@Q!s%&2Q!s202!s8'!s+%!tm&AO1!s$AS1Bg006LS1Cg006lS1Dg0081g0096S1EQ!s%~!s%~!s%~!s%~!s%~!s%8g009US1F!xw%G!s,%H!y1,IO1!s$~!s$~!s$~!s$@S1Jg00:4S1KO2g00;NS1LQ1DO1O3S1MO4g00;nS1Ng00<IS1OQ1MO1S1Pg00=PS1QQ1>f2Q!}J$>US1R!sF&SO4Q!s[$?_S1Tg00@;S1Uf2O2S1VQ1Tf2Q1?!~V$4O1S1WO1S1XO2S1YO2Q1=Q1>f4g00@YS1Z!t+%A6S1[f3!s]$6O1S1\O!st$]Q1CQ1Dg0123S1^g00BXS1_Q19g0138S1`f3O1O2O1!sO%Q1^Q!sE'4MS1a!sE=5bS1b!sE=77S1c!sE,!vU'!s$&4!#61$f0Q1PQ!vF%5Q1BQ!v9&Q1TQ1Uf5O2Q1Tf5Q1XO2!wH$DSS1dg00DoS1eQ1;O1S1fg00EOS1gQ1;Q1K!t:$!s?$hO3Q1f!t,&8Q1Bf0O4i201lpB0120f1Q1Kg00El!s`%O2O6!sT&7!t[$K!xP$FJS1iQ1O!uZ2Q1`f7!ut8Q1a!s@<b!s@<c!s@,!vK1S1jO1S1k!u?,Z!tl$[f7Q1\O2S1lO2S1mQ1RQ1jO1O4S1ng00Fe!ve&7O2S1oQ1Tf7!vh$!z:%GBS1p!w2$!s+2pO2S1qO2S1rO2S1sO2Q!sd%8!sd&i!sM$sg00G^S1t!s7'rQ!s2,q!s2-p!s2$tO4!s$%i212H0!wH$1i221H!s1$2f1O5Q1keg00IXS1ug00JCS1vQ1<Q!{L'J]S1wg00K=S1xQ1lO1S1yO1S1zO2S1{Q1mO3S1|Q!s\1K]S1}Q1UQ!vF%~O2S20!sR$g00L:S21!sT$<!s]%O1Q1<f0i231x!th$3!s>-Q1<g00L_!s9%f1f0O3O1i241y!sR$4!sX'{Q20g00M=S22!t+'!s%/Z!t3$!sT'!s19Z!t?+McS!sB$g00N=!s<+N`Q1Z!tR$2O4O2i251m!sb$5i261n!s1$6!y@$BQ!se$Q1BO2Q1zQ1~g00ODS24g00OiS25!ti-w!s%$!ta825!so'wf0O1O2!sI'yQ1~Q24Q1<Q!sr,x!sl0w!s:$}Q1Uf0!s_'S26g00PHS27Q1lQ1l!t,'lO2O<O<OBQ1mQ1m!s='mO2O<g00Q5S28!x@'g00QWS29!{<%R1S2:!sA'!xw'~Q1lO3!{_$!{y$lQ1U!sD0UO3O2O2!tn%Q1[f8!|h%2;O2Q1<p-0p-0!uN'Cg00RMS2<g00S9S2=g00U:S2>!w]%SeS2?!sO$GO2S2@Q!s4&FO2S2A!z3$TNS2BQ!sW$Q2AQ2@!s<$UcS2CO2O2S2DQ1CQ2<Q2=Q!s}'VO!s-%W8!s-&Y!#DD$2!se$Q2AO3S2EQ!s~'g018M!s-%96!tN$\O2!sL$!t^'HO2O3Q!t@%!t='BQ2E!s9$Q1LQ2<!#42&Q1e!s4$g00X7!tM%XUQ1<f2O2f1g00Y3!|0$O4S2Fg00YQS2G!s8$g00YoS2Hg00ZSS2I!s;'[>S2Jg00[]S2KQ2Kg00\=S2Lg00\]S2MQ!sQ&Q2JQ!sG$Q!sB$]AS2N!sB;eS2O!sB7f4O6g00^IS2P!sb:^mS2Q!uO%_XS2R!v?$3O2S2Sg00`;S2Tg00aE!ww$!sD%2!wE&S2Ug00ahS2V!w,'O3S2WO4g00bKS2XO7O7S2YQ!u09Q!tc9Q!t^$Q2Wg00bkS2ZQ!t-&UO2S2[O4Q2XO7!scBSQ2TQ!sS+S2\O7O7g00cRS2]Q2KO1Q2H!sg9!tzW[Q2ZQ2U!tj+!wT95O6S2^O7Q!tQ+!s{>g00`bS2_!t-$!uw%BO2S2`Q2SO3!uU$!sB%`Q2WO3!tI&O8O8g00d4!t#,LO2S2ag00dVf0f2Q23g00eHS2bg00ehS2c!~o%!s6$fHf0f2O2Q2cO3dg00g4!wB%f1O3O4S2di274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#5[$;i2<4__p!sB%<i2=4__p!sB%=!#4#/29Q1Nf!#4e%f0Q1[f1!#4U%eO!zk$f!#57%2e!#57,f0Q1UO3S2g!~H%NQ1Vf4!#5U+ZQ1B!uc$1]O3!#Bu$!s++12:!s+$;!s+$<!s+$=f0Q1Tf:!#>K$!#6k%[f:!tY&hO2f:f1f2f4O6i2>7__arith!v#$>i2?2z0!s2$?!s+$1O4Q1|Q1d!tZ+Q1wQ1xQ2;O1S2iO1O!#</$QQ1>f:f0Q1gQ1;g019_S2j!#Bi+9!#As&gQ1;Q!s@,a!s@<b!s@<c!s@,h!#Bd'2kO4i2@1z!wa$@g00gSf8!y=%9!w1&8!w1$!s60?!#3-$!s;4!#3F%1S2l!sC5!#UH'2m!sC54O1S2n!s[8!s{,oO1S2p!sK5AO1S2q!sc8!tC,rO1S2s!sK55O1S2tO3!s;,X!#<#$!s$1!s],9!v-29!v-79Q!uy19Q!ul19Q!ud19Q!uO19Q!uG19Q!u219Q!u&-9!u&8!sC$fg00hiS2uQ1;Q1Ig00iHS2v!s4$xQ2hO1S2wQ1C!z=$0ifS2xQ1:Q1Ug00jIS2y!s4%!#8N$z!sO%Q!s/c!t1%!#\$/Q1@Q2r!wp%{!#Qa'2|Q!tP%2|O2O3!sf4!#\9&!sY/}!sY'}!sY83O1!sG&!w|'!uQ$~!u?]2n!t@'n!sr$30!sN3!s85!s`&t!s`'t!s`%1!s`K!v[,!{J%WO1S32!u{+33!t#&33!t#%4!vY62o!sR%5!sR'5!sR%6!tr1l!tr'l!sE%7!vHW!ux<p!t+'p!wt/!uc2\!wx'!#?n$38!t,4!vW5!uh'!uE+!u/rq!u/'q!u/>?Q17O1S39!w%'9!u7%:!t54:!u7~!u72!s868!s8E!uH,8O1S3;!uH';!uH%<!sM332O1S3=!sM'=!sM%>!uBa1!u0F!vzG!t|'!t^~!t^'!}f08!}$%?!v4'?!v4%@!sm4@!u%~!u%3:!tLE!s/,~!t^s!tLF!t$,!#7L3!{2+!t^~!tL4!t^?8!t^m!#C+'!s$~!s$~!s$~!s$JS3AO3O3!#G03`f:!#G~;!s@;b!s@<c!s@,!wx-f0!#Bz%:Q1UO3g00H:S3B!#N0$!s+$!#g6&0O2Q1Tf0!#g6%!#C<$Q!#C7&Q!#C2+eO1Q!uH<1!uH<!s@;b!s@<c!s@,!uH-i2A2HlpB112ApB0120S3C!u=+!#NZ%!s1%XO2S3DO2g00k<S3E!uD61[!sP$\!t5$!uL%S3F!uO5Q1U!uP;!sA=b!sA=c!sA-!#Lu+3GQ23Q1e!#S^$1C!wm'!s/bL!sv$O3S3HO!zZ1!xU%e!#\$&lZS3I!v8$<g00m6Q1:O1S3JQ3FO4Q!sA'Q3JQ3GO4O3dO3!wI$Af;f0f5O7!s4$2f0O1!#JA+:!#K^6:!#K^1:!#K^1:!#K^1:!#K^1:!#K^1:!#K^1:!#K^-:!#K^8!sS+;!tp7;!tp2;!tp2;!tp2;!tp2;!tp2;!tp2;!tp/;!tp6!sA$!}871[f!#^J$S3K!}B?<!}B<!s@;b!s@<c!s@,!#3d6<!v`-!#3d%!#LR%!}R0!#LX&!s6$!sG&!#3u%!}T<!sM'!}Y1L!}Y7!t,&!}^<!sF@b!sFBc!sF3!}m-M!}m52n!}@3!s86t!sJ6!}Z@!}:1L!}K3M!}K1=f0f7!}K9<!{D2<!{D2<!{D2<!{D2<!{D2<!{D2<!{D/<!{D7!sQ+=!tY2=!tY2=!tY2=!tY2=!tY2=!tY2=!tY/=!tY4!s?$!|u:>!z51!|r6>!|r<!s@;b!s@<c!s@,!|r7>!vF%!|m%2l!|h02l!|c%2l!|^C2l!|Y3N!|Y62l!|T<!sA<b!sA=c!sA-!|E-O!|EHp!#:q3\!|W6!|ENN!|E3O!|E1?f0f9!|E9>!zZ2>!zZ2>!zZ2>!zZ2>!zZ2>!zZ/>!zZ5!sO+?!tG2?!tG2?!tG2?!tG2?!tG2?!tG/?!tG2!s=$!{y:@!{yD@!{y<!s@;b!s@<c!s@,!{y7@!v4%!{y&m!{y1m!{y&m!{yDm!{y3P!{y7m!{y=m!{y=m!{y=m!{y6Q!{yHq!s8339!s86!{y,S3R!{|DP!{|3Q!{|1Af0f;!{|9@!zK2@!zK2@!zK2@!zK2@!zK/@!zK3!sM+A!t52A!t52A!t52A!t52A!t5/A!t50!{X?B!{XDB!{X<!s@;b!s@<c!s@,!{X7B!uz%!{X&n!{X1n!{X&n!{XDn!{X3S!{X7n!{X=n!{X=n!{X=n!{X6T!#ArX!#8S41\!#8SNS!{U3T!{U1Cf0f=!{U9B!z62B!z62B!z62B!z6/B!z61!sK+C!s{2C!s{2C!s{2C!s{/C!s{-!{1?D!{1DD!{1<!s@;b!s@<c!s@,!{17D!uh%!{1&p!{11p!{1&p!{1Dp!{13U!{17p!{1=p!{1=p!{1=p!{16V!{16t!ze7!#74DU!z]3V!z]1Ef0f?!z]9D!yP2D!yP2D!yP/D!yP/!sI+E!si2E!si2E!si/E!si+!z9?F!z9DF!z9<!s@;b!s@<c!s@,!z97F!uV%!z9&q!z91q!z9&q!z9Dq!z93W!z97q!z9=q!z9=q!z9=q!z96X!z9J!#>d2?!s86!#6DMW!ze3X!ze1Gf0fA!ze9F!yj2F!yj/F!yj,!sG+G!sW2G!sW/G!sW&!zA?H!zADH!zA<!s@;b!s@<c!s@,!zA7H!uD%!zA&s!zA1s!zA&s!zADs!zA3Y!zA7s!zA=s!zA=s!zA=s!zA6Z!zAG!#F#5!zA4!s/,!#[B&!#cG&!zVLY!zV3Z!zV1If0fC!zV9H!ym/H!ym'!sE+I!sE/I!sE$!z2?J!z2DJ!z2<!s@;b!s@<c!s@,!z27J!u2%!z2&t!z21t!z2&t!z2Dt!z23[!z27t!z2=t!z2=t!z2=t!z26\!z25!yxG2l!yx3!sF2n!z2V[!z23\!z21Kf0fE!z20!w\'!y[$!#de%X!w\&3D!w_$X!wTC1X!wT3]!wT61X!wT<!sA<b!sA=c!sA-!wT-^!wTG!wB:!wYC1\!wYV]!wY3^!wYBn2001000010211000!s'$!sF~!sF51!sF~!sFZi2B1opB212B!#5B82i!#56<8!#56;!s@;b!s@<c!s@,!#56,Q1d!#6~;9!|+$S3_O1S3`!tt+!$bW&;!$FU+2wO1O2f0O!$[n$0g00m`f:Q1BQ3AQ3`Q1If2Q1ug00o=S3ag00oW!s>%O2S3bQ1J!#6@$1Z!$WQ%3_O2S3cQ2tO2S3d!$0K&!s%-!$:Y$!$;5+eO2Q21!$ZE%3aQ1wQ1Tg00onQ3bQ3dQ22Q25!s%&1!$[\%g010P!$[a&wQ1Zg0110Q3`Q3c!$[>C26Q27Q3_Q3_!$Zg%3_O2O<!vf$t!s9&2tO2OBQ1JQ3e!sL'e!sL$!$[0$3_!#;h%N!$K9%!s7$1v!sO$cQ3_O!$Z~+3_!$Z~-3c!$Z~22hO!$Zt+!$Zw-Q2<Q2D!$XJ+Q!$XF%Q2FQ!$Ww%!$S7;!$WY7Q!$UM=^Q!$T>$Q!$T9Y!$Sd86O6!$TTAUQ!$VK+XO2!$S9&!$T>H!$Su&S!sh&!$Bl$!sx,!wz$!$T3+Q2aQ2d!$S'$!$Rw$!$Rn$!y3$:!s+$;!s+$<!s+$=i2C4__p!#6:$C!wg329Q2fQ1Nf3Q!$R''f5Q!$o|$TQ1Zf2!#?J$3eO2!$R$F!s+$Cf0!#@-$f<!sn%3K!yU%!y~&KO2f<f1f2f6O!u;%>!$Qv13aQ3bg011SQ1;Q3AO2O2eO7Q2kf0O6!sM$2!~c&2;!~^$!s;+neO4i2D2BA!s8$D!uo$!$,J$Di2E2_!$j<$E!$fe$n21!#69&12!s/$!#6W&!#3V$!s+$5o").
Qed.

(** the row's fields are u16 *)
Lemma cfg_row_range : forall l, 0 <= l <= 9 ->
  0 <= cfg_good l < 2^16 /\ 0 <= cfg_lazy l < 2^16 /\ 0 <= cfg_nice l < 2^16 /\ 0 <= cfg_chain l < 2^16.
Proof.
  intros l Hl. destruct (ten_cases l Hl) as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
    vm_compute; repeat split; discriminate.
Qed.

(* ===================================================================== *)
(** ** + 0xa4: the arguments, the function classes, the flush test *)

(** [nl] is the level after Z_DEFAULT_COMPRESSION -> 6; [lv0] / [st0] / [lf0] the state's level, strategy, last_flush.
    Three exits: bad arguments (+ 0x5c, a0 = Z_STREAM_ERROR), the flush (deflate(strm, Z_BLOCK) called, ra = + 0x170,
    s4 / s5 = level / strategy), no flush (+ 0x110, a0 = the old level). Nothing is written. *)
Lemma dp_args : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s pv level strategy nl lv0 st0 lf0 : Z),
  0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 -> nl = (if level =? -1 then 6 else level) ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lv0)] -> 0 <= lv0 <= 9 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 st0)] -> -2^31 <= st0 < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__last_flush) [C4 (Z_to_bv 64 lf0)] -> -2^31 <= lf0 < 2^31 ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  ((nl < 0 \/ 9 < nl \/ strategy < 0 \/ 4 < strategy) ->
   forall a1' a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1' (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x5c))) fc None m (seg_rom psegs))) ->
  (0 <= nl <= 9 -> 0 <= strategy <= 4 ->
   (strategy <> st0 \/ DeflateParams.cfg_func lv0 <> DeflateParams.cfg_func nl) -> lf0 <> -2 ->
   forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x170))) sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv)
                (Z_to_bv 64 pv) (Z_to_bv 64 5) (Z_to_bv 64 strategy) a3' a4' a5' a6 a7
                (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_deflate) fc None m (seg_rom psegs))) ->
  (0 <= nl <= 9 -> 0 <= strategy <= 4 ->
   ((strategy = st0 /\ DeflateParams.cfg_func lv0 = DeflateParams.cfg_func nl) \/ lf0 = -2) ->
   forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 lv0) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 (Z_to_bv 64 AddrU.d_configuration_table)
                (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x110))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 level) (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0xa4))) fc None m (seg_rom psegs)).
Proof.
  intros until lf0. intros SR SH S8 LR STR Enl CLV LVR CST STR0 CLF LFR CTAB KBAD KCALL KSW.
  (* + 0xb0 on, with the level normalised *)
  assert (REST : -2^31 <= nl < 2^31 ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
               (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0xb0))) fc None m (seg_rom psegs))).
  { intros NLR.
    (* li a3,4 ; bltu (strategy) *)
    zstep. zstep.
    destruct (Z_lt_le_dec 4 strategy) as [S4|S4]; [|destruct (Z_lt_le_dec strategy 0) as [S0|S0]].
    { br_t_by B0 ltac:(uland B0). try clear B0. apply KBAD. lia. }
    { br_t_by B0 ltac:(uland B0). try clear B0. apply KBAD. lia. }
    br_f_by B0 ltac:(uland B0). try clear B0.
    (* li a3,9 ; bltu (level) *)
    zstep. zstep.
    destruct (Z_lt_le_dec 9 nl) as [L9|L9]; [|destruct (Z_lt_le_dec nl 0) as [L0|L0]].
    { br_t_by B1 ltac:(uland B1). try clear B1. apply KBAD. lia. }
    { br_t_by B1 ltac:(uland B1). try clear B1. apply KBAD. lia. }
    br_f_by B1 ltac:(uland B1). try clear B1.
    (* lw level ; li 10 ; bgeu (the table index guard) ; slli ; auipc ; addi ; not ; bltu (the pointer guard) *)
    zstep. rewrite (sx32_small lv0) by lia. zstep. zstep. ubf B2. try clear B2.
    zstep. zstep. zstep. zstep. rewrite Z.shiftl_mul_pow2 in * by lia.
    zstep. ubf B3. try clear B3.
    (* lw strategy ; bne *)
    zstep. rewrite (sx32_small st0) by lia. zstep.
    assert (T104 : (strategy <> st0 \/ DeflateParams.cfg_func lv0 <> DeflateParams.cfg_func nl) -> forall a3' a4' : word,
      evt psegs Q
        (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 lv0) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                 a3' a4' a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table)
                 (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x104))) fc None m (seg_rom psegs))).
    { intros DIF a3' a4'.
      (* lw last_flush ; li -2 ; bne *)
      zstep. rewrite (sx32_small lf0) by lia. zstep. zstep.
      destruct (Z.eq_dec lf0 (-2)) as [E2|N2].
      - ubf B4. try clear B4. apply KSW; [lia | lia | right; exact E2].
      - ubt B4. try clear B4.
        (* mv s4,a1 ; li a1,5 ; mv a0,s1 ; mv s5,a2 ; jal deflate *)
        do 5 zstep. apply KCALL; [lia | lia | exact DIF | exact N2]. }
    destruct (Z.eq_dec strategy st0) as [ES|NS].
    2: { ubt B4. try clear B4. apply T104. left; exact NS. }
    ubf B4. try clear B4.
    (* slli ; bltu (the pointer guard) ; two adds ; the two rows' function pointers ; beq *)
    pose proof (cfg_fptr_cell m lv0 CTAB LVR) as CF0. pose proof (cfg_fptr_cell m nl CTAB ltac:(lia)) as CF1.
    pose proof (cfg_fptr_range lv0) as FR0. pose proof (cfg_fptr_range nl) as FR1.
    zstep. rewrite Z.shiftl_mul_pow2 in * by lia. zstep. ubf B5. try clear B5.
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (DeflateParams.cfg_func lv0) (DeflateParams.cfg_func nl)) as [EF|NF].
    - pose proof (proj2 (cfg_fptr_eq lv0 nl) EF) as EP. rewrite EP in *.
      ubt B6. try clear B6. apply KSW; [lia | lia | left; split; [exact ES | exact EF]].
    - assert (NP : cfg_fptr lv0 <> cfg_fptr nl) by (intros E; apply NF; apply (proj1 (cfg_fptr_eq lv0 nl) E)).
      ubf B6. try clear B6. apply T104. right; exact NF. }
  destruct (Z.eq_dec level (-1)) as [EL|NL].
  - subst level. cbn in Enl. subst nl.
    zstep. zstep. ubf B0. try clear B0. zstep. apply REST. lia.
  - rewrite (proj2 (Z.eqb_neq _ _) NL) in Enl. subst nl.
    zstep. zstep. ubt B0. try clear B0. apply REST. lia.
Qed.

(* ===================================================================== *)
(** ** + 0x170: back from deflate(strm, Z_BLOCK) *)

(** [rc] is deflate's return; [ai] the stream's avail_in, [bs] / [ss] / [la] / [lv1] the new state's block_start,
    strstart, lookahead, level. The UBSan checks of `(s->strstart - s->block_start) + s->lookahead` (long arithmetic)
    need [ss - bs + la < 2^63]. Exits: rc = Z_STREAM_ERROR or Z_BUF_ERROR (+ 0x5c), else the level switch at + 0x114
    (lv1 <> level) or + 0x254 (lv1 = level). Nothing is written. *)
Lemma dp_post : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s pv nl strategy rc ai bs ss la lv1 : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  -2^31 <= rc < 2^31 -> 0 <= nl <= 9 -> -2^31 <= strategy < 2^31 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)] -> 0 <= ai < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__block_start) [C8 (Z_to_bv 64 bs)] -> -2^63 <= bs < 2^63 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 ss)] -> 0 <= ss < 2^32 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__lookahead) [C4 (Z_to_bv 64 la)] -> 0 <= la < 2^32 ->
  bs <= ss -> ss - bs + la < 2^63 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lv1)] -> 0 <= lv1 <= 9 ->
  (rc = -2 -> forall a3' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2 a3' a4 a5 a6 a7
                s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x5c))) fc None m (seg_rom psegs))) ->
  (rc <> -2 -> (ai <> 0 \/ ss - bs + la <> 0) -> forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-5)) a1 a2 a3' a4' a5' a6 a7
                s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x5c))) fc None m (seg_rom psegs))) ->
  (rc <> -2 -> ai = 0 -> ss - bs + la = 0 -> lv1 <> nl -> forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 lv1) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x114))) fc None m (seg_rom psegs))) ->
  (rc <> -2 -> ai = 0 -> ss - bs + la = 0 -> lv1 = nl -> forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 lv1) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
             s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x170))) fc None m (seg_rom psegs)).
Proof.
  intros until lv1. intros PVR PVH PV8 SR SH S8 RCR NLR STR CAI AIR CBS BSR CSS SSR CLA LAR BSS SUM CLV LVR K2 K5 KSW KSAME.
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
  (* ld block_start ; lwu strstart ; sgtz ; sub ; slt ; bne (the subtraction's overflow trap) *)
  zstep. zstep. rewrite ?(zx32_smallP ss) by lia. step. step. step. step. rewrite (sub_trap_ok ss bs) by lia. cbn [negb].
  (* lwu lookahead ; add ; slt ; slti ; bne (the addition's overflow trap) ; bnez *)
  step. rewrite ?(zx32_smallP la) by lia. step. step. step. step.
  rewrite !sub_bs_la_eq, !sub_bs_eq. rewrite (add_trap_ok ss bs la) by lia. cbn [negb].
  zstep.
  destruct (Z.eq_dec (ss - bs + la) 0) as [S0|SN].
  2: { ubt B4. try clear B4. apply K5; [exact N2 | right; exact SN]. }
  ubf B4. try clear B4.
  (* mv a1,s4 ; mv a2,s5 ; lw level ; bne a0,s4 ; j *)
  zstep. zstep. zstep. rewrite (sx32_small lv1) by lia. zstep.
  destruct (Z.eq_dec lv1 nl) as [EL|NL].
  - ubf B5. try clear B5. zstep. apply KSAME; assumption.
  - ubt B5. try clear B5. apply KSW; assumption.
Qed.

(* ===================================================================== *)
(** ** the level switch *)

(** + 0x110 (no flush): beq old level, level *)
Lemma dp_sw0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lv nl strategy : Z),
  0 <= lv <= 9 -> 0 <= nl <= 9 ->
  (lv = nl -> evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 lv) (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs))) ->
  (lv <> nl -> evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 lv) (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x114))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 lv) (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x110))) fc None m (seg_rom psegs)).
Proof.
  intros until strategy. intros LVR NLR KS KD.
  zstep. destruct (Z.eq_dec lv nl) as [E|N].
  - ubt B0. try clear B0. apply KS. exact E.
  - ubf B0. try clear B0. apply KD. exact N.
Qed.

(** + 0x114 (old level <> level): from level 0 with matches, slide_hash (matches 1; back at + 0x144, a jump to + 0x21c)
    or CLEAR_HASH's head[hash_size - 1] = 0 and memset of the rest (matches 2; zlib 1.4,                  , read in
    the 1.4 UBSan ELF at deflate+0x62c / deflate+0x630: the memset returns to + 0x218, where CLEAR_HASH's `s->slid = 0` is stored
    (dp_slid218) before + 0x21c; the offset map had written + 0x21c), then + 0x21c (matches := 0); otherwise straight
    to the row stores at + 0x228. s1 is &s->matches from here on. *)
Lemma dp_sw : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s lv nl strategy mt hs ph : Z) (jlast : word),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  0 <= lv <= 9 -> 0 <= nl <= 9 -> lv <> nl ->
  ro_cells psegs m (s + AddrU.o_deflate_state__matches) [C4 (Z_to_bv 64 mt)] -> 0 <= mt <= 2 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^64 ->
  (lv = 0 -> mt = 2 -> rw_cells psegs m (ph + 2 * (hs - 1)) [C2 jlast]) ->
  ((lv <> 0 \/ mt = 0) -> forall (a0' s1' a3' a4' a5' : word),
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3' a4' a5' a6 a7
                (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4 s5
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x228))) fc None m (seg_rom psegs))) ->
  (lv = 0 -> mt = 1 -> forall (a3' : word),
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x144))) sp gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) (Z_to_bv 64 s) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4 a5 a6 a7
                (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_slide_hash) fc None m (seg_rom psegs))) ->
  (lv = 0 -> mt = 2 -> forall (m1 : mem) (a4' a5' a6' : word),
     mem_inv psegs m1 -> munch [(ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x218))) sp gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) (Z_to_bv 64 ph) (Z_to_bv 64 0)
                (Z_to_bv 64 (2 * (hs - 1))) (Z_to_bv 64 (2 * (hs - 1))) a4' a5' a6' a7
                (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_memset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 lv) (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
             (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x114))) fc None m (seg_rom psegs)).
Proof.
  intros until jlast. intros MI SR SH S8 LVR NLR LNE CMT MTR CHS HSR CHD PH0 PH2 PHH CLAST K224 KSL KMS.
  (* bnez old level *)
  zstep. destruct (Z.eq_dec lv 0) as [L0|LN].
  2: { ubt B0. try clear B0. apply K224. left; exact LN. }
  ubf B0. try clear B0.
  (* lui ; addiw ; add (s1 = &s->matches) ; lw matches ; beqz *)
  zstep. zstep. zstep. zstep. rewrite (sx32_small mt) by lia. zstep.
  destruct (Z.eq_dec mt 0) as [M0|MN].
  { ubt B1. try clear B1. apply K224. right; exact M0. }
  ubf B1. try clear B1.
  (* li a3,1 ; bne *)
  zstep. zstep.
  destruct (Z.eq_dec mt 1) as [M1|M2].
  - (* slide_hash: mv s4,a1 ; mv s5,a2 ; mv a0,s0 ; jal *)
    ubf B2. try clear B2. do 4 zstep. apply KSL; assumption.
  - (* CLEAR_HASH: lw hash_size ; ld head ; addi ; slli ; srli ; add ; bltu (no wrap) ; snez ; seqz ; xor ; beqz (the
       p + i guard) ; beqz head ; mv s4,a1 ; andi ; bnez (alignment) ; mv s5,a2 ; sh zero ; mv a2,a3 ; jal memset *)
    assert (MT2 : mt = 2) by lia. pose proof (CLAST L0 MT2) as CL.
    pose proof (munch_refl [(ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    ubt B2. try clear B2.
    zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep. rewrite (lsl32_srl31 hs) in * by lia.
    zstep. zstep. ubf B3. try clear B3.
    zstep. zstep. zstep. rewrite (ptr_guard_xor ph (ph + 2 * (hs - 1))) by lia. zstep. ubf B4. try clear B4.
    zstep. ubf B5. try clear B5.
    zstep. zstep. zstep.
    br_f_by B6 ltac:(apply B6; change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2;
                     Z.div_mod_to_equations; lia). try clear B6.
    remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
    zstep. zstep. zstep. zstep.
    subst ha.
    replace (Z.land (ph + 2 * (hs - 1)) 1) with 0
      by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2; Z.div_mod_to_equations; lia).
    eapply KMS; eassumption.
Qed.

(** + 0x144 (back from slide_hash): j + 0x218 *)
Lemma dp_j144 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x21c))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x144))) fc None m (seg_rom psegs)).
Proof. intros until t6. intros K. zstep. exact K. Qed.

(** + 0x218 (zlib 1.4; back from CLEAR_HASH's memset): slid := 0 (`sw zero,32(s1)`, the 4 bytes at s + 5960), on to
    + 0x21c *)
Lemma dp_slid218 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s : Z) (jsl : list byte),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  (forall (m1 : mem), mem_inv psegs m1 -> munch [(s + 5960, s + 5964)] m m1 ->
     wmono psegs m m1 -> rw_cells psegs m1 (s + 5960) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x21c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x218))) fc None m (seg_rom psegs)).
Proof.
  intros until jsl. intros MI SR SH CSL K.
  pose proof (munch_refl [(s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* sw zero,32(s1) *)
  zstep. eapply K; eassumption.
Qed.

(** + 0x21c: matches := 0, then level / strategy back from s4 / s5, on to + 0x228 *)
Lemma dp_fin218 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s nl strategy : Z) (jmt : word),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  rw_cells psegs m (s + AddrU.o_deflate_state__matches) [C4 jmt] ->
  (forall (m1 : mem), mem_inv psegs m1 -> munch [(s + 5928, s + 5932)] m m1 ->
     wmono psegs m m1 -> rw_cells psegs m1 (s + AddrU.o_deflate_state__matches) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) a0 (Z_to_bv 64 nl)
                (Z_to_bv 64 strategy) a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x228))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x21c))) fc None m (seg_rom psegs)).
Proof.
  intros until jmt. intros MI SR SH CMT K.
  pose proof (munch_refl [(s + 5928, s + 5932)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* sw zero ; mv a2,s5 ; mv a1,s4 *)
  zstep. zstep. zstep. eapply K; eassumption.
Qed.

(** the return through the epilogue with Z_OK: the post of the paths that store the row (dp_set) or only the strategy
    (dp_same) *)
Definition dp_ok_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo : Z) (W : list (Z * Z)) (m : mem) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ P m'.

(** + 0x254 (the level unchanged): li a0,0 ; strategy stored ; the epilogue *)
Lemma dp_same : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7
     ra' s0' s1' s2' s3' s4' s5' : word) (lo s strategy : Z) (j : list byte) (jst : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  rw_cells psegs m (s + AddrU.o_deflate_state__strategy) [C4 jst] ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               [(s + 200, s + 204)] m
               (fun m' => rw_cells psegs m' (s + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 strategy)]))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 a1 (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs)).
Proof.
  intros until jst. intros MI ST LOSP FR SR SH SS CST.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 200, s + 204)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* li a0,0 ; sw strategy ; j ; the epilogue *)
  zstep. zstep. zstep. do 9 zstep.
  apply evt_done. unfold dp_ok_post. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|]. eassumption.
Qed.

(** + 0x224: level, the row's four fields and the strategy stored; the epilogue *)
Lemma dp_set : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7
     ra' s1' s4' s5' : word) (lo s nl strategy : Z) (j : list byte) (jmc jml jlv jst jgd jnc : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) -> 0 <= nl <= 9 ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  (s + 5968 <= AddrU.d_configuration_table \/ AddrU.d_configuration_table + 160 <= s) ->
  rw_cells psegs m (s + AddrU.o_deflate_state__max_chain_length) [C4 jmc] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__max_lazy_match) [C4 jml] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__level) [C4 jlv] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__strategy) [C4 jst] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__good_match) [C4 jgd] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__nice_match) [C4 jnc] ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               [(s + 188, s + 212)] m
               (fun m' => rw_cells psegs m' (s + AddrU.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain nl))]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy nl))]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 nl)]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 strategy)]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good nl))]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice nl))]))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
             s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x228))) fc None m (seg_rom psegs)).
Proof.
  intros until jnc. intros MI ST LOSP FR SR SH SS NLR CTAB STB HMC HML HLV HST HGD HNC.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 188, s + 212)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (cfg_row_cell m nl CTAB NLR) as ROW.
  (* slli ; sw level ; bltu (the pointer guard) ; add ; four lhu ; four sw *)
  zstep. rewrite Z.shiftl_mul_pow2 in * by lia. zstep. zstep. ubf B0. try clear B0.
  zstep. remember (AddrU.d_configuration_table + nl * 16) as rb eqn:Erb in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. subst rb.
  (* li a0,0 ; sw strategy ; j ; the epilogue *)
  zstep. zstep. zstep. do 9 zstep.
  apply evt_done. unfold dp_ok_post. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  pose proof (cfg_row_range nl NLR) as (RG1 & RG2 & RG3 & RG4). rewrite !zx16_smallP in * by lia.
  repeat (split; [eassumption|]). eassumption.
Qed.

(* ===================================================================== *)
(** ** slide_hash(s) (deflate.c), the callee of the level switch: head[] then prev[] slid down by w_size *)

(** one entry, `(Pos)(m >= wsize ? m - wsize : NIL)` (DeflateLz.slide_hash_loop's step without its wrap16) *)
Definition slid (ws v : Z) : Z := if ws <=? v then v - ws else 0.

Lemma slid_range : forall ws v, 1 <= ws -> 0 <= v < 2^16 -> 0 <= slid ws v < 2^16.
Proof. intros ws v Hw Hv. unfold slid. destruct (Z.leb_spec ws v); lia. Qed.

Lemma swrap_small32 : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** the loop's counter after addiw -1 *)
Lemma swrap_dec : forall n, 1 <= n <= 2^30 -> bv_swrap 32 (n + -1) = n - 1.
Proof. intros n Hn. apply swrap_small32. lia. Qed.

(** the walker's form of the entry's new value (lhu ; subw ; sltu ; addi -1 ; and) *)
Lemma slide_word : forall v ws, 0 <= v < 2^16 -> 1 <= ws <= 2^15 ->
  Z.land (Z.land (Z.b2z (v <? Z.land (bv_swrap 32 (v - ws)) 18446744073709551615) + -1) 18446744073709551615)
    (Z.land (bv_swrap 32 (v - ws)) 18446744073709551615) = slid ws v.
Proof.
  intros v ws Hv Hw. rewrite swrap_small32 by lia. unfold slid.
  destruct (Z.leb_spec ws v).
  - rewrite (land_pos64 (v - ws)) by lia. replace (v <? v - ws) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change (Z.land (0 + -1) 18446744073709551615) with 18446744073709551615.
    rewrite Z.land_comm. apply land_pos64. lia.
  - rewrite (land_neg64 (v - ws)) by lia. replace (v <? v - ws + 2^64) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
Qed.

(** a u16 store the walk made, as an E1 cell *)
Lemma rw_C2_cell : forall (m : mem) a v, rw_cells psegs m a [C2 (Z_to_bv 64 v)] -> MemRel.cell psegs m a 2 v.
Proof.
  intros m a v ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (bytes_at_rdn psegs m a _ 0 2 B ltac:(rewrite length_le2; lia)) as R.
  rewrite Z.add_0_r in R. unfold wa in R. unfold MemRel.cell, SymEx2Expr.zw.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CkP.BridgeKit.rdn_conv. rewrite R. rewrite CellBridge.le2_Z_to_bv. reflexivity.
Qed.

(** an E1 u16 cell inside a writable range, as the walk's rw_cells (ZdReset2U.cell_rw_C2_in) *)
Lemma cell_rw_C2_inP : forall (m : mem) a v A n, MemRel.cell psegs m a 2 v -> wr_at psegs m A n ->
  A <= a -> a + 2 <= A + n -> 0 <= a -> rw_cells psegs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C2 psegs m a v C); lia|].
  cbn [cells_size csize]. apply (wr_at_sub m A n); first [exact W | lia].
Qed.

(** one step of the loop's array: entry n - 1 becomes slid *)
Lemma slide_cells_step : forall (m m' : mem) P hs n ws (f : Z -> Z),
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

Lemma slide_cells_all : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegs m P 2 2 hs (fun i => if i <? 0 then f i else slid ws (f i)) ->
  MemRel.cells psegs m P 2 2 hs (fun i => slid ws (f i)).
Proof.
  intros m P hs ws f C i Hi. specialize (C i Hi). cbv beta in C. rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)) in C. exact C.
Qed.

Lemma slide_cells_none : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegs m P 2 2 hs f -> MemRel.cells psegs m P 2 2 hs (fun i => if i <? hs then f i else slid ws (f i)).
Proof.
  intros m P hs ws f C i Hi. cbv beta. rewrite (proj2 (Z.ltb_lt i hs) ltac:(lia)). exact (C i Hi).
Qed.

(** an array of u16 E1 cells outside the stores' intervals is unchanged *)
Lemma cells2_munch : forall W (m m' : mem) P n (f : Z -> Z), MemRel.cells psegs m P 2 2 n f -> munch W m m' ->
  0 <= P -> P + 2 * n <= 2^64 -> (forall i, 0 <= i < n -> disjoint_from W (P + 2 * i) 2) -> MemRel.cells psegs m' P 2 2 n f.
Proof.
  intros W m m' P n f C MU HP HPn D i Hi.
  eapply cell_munch; [apply C; exact Hi | exact MU | lia | cbn; lia | exact (D i Hi)].
Qed.

(** + 0x38: the head loop, n entries still to slide (a2 = n, a3 = &head[n]) *)
Lemma sh_loop1 : forall (K : nat) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph n : Z) (fh : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= hs -> hs <= 65536 -> 1 <= ws <= 32768 -> 0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^47 ->
  (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) ->
  mem_inv psegs m -> munch [(ph, ph + 2 * hs)] m0 m -> wmono psegs m0 m -> wr_at psegs m0 ph (2 * hs) ->
  MemRel.cells psegs m ph 2 2 hs (fun i => if i <? n then fh i else slid ws (fh i)) ->
  (forall (m1 : mem) (a2' a3' a6' a7' : word),
     mem_inv psegs m1 -> munch [(ph, ph + 2 * hs)] m0 m1 -> wmono psegs m0 m1 ->
     MemRel.cells psegs m1 ph 2 2 hs (fun i => slid ws (fh i)) ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) a2' a3' (Z_to_bv 64 0) (Z_to_bv 64 3) a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_slide_hash + 0x64))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) (Z_to_bv 64 n) (Z_to_bv 64 (ph + 2 * n))
             (Z_to_bv 64 0) (Z_to_bv 64 3) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_slide_hash + 0x38))) fc None m (seg_rom psegs)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros Q m0 m F fc ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph n fh
    HK HN HSR WSR PH0 PH2 PHH FR MI MU WM WR C KX.
  (* bltu (p >= 3) ; bnez (alignment) ; addi -2 *)
  zstep. ubf B0. try clear B0. zstep. ubf B1. try clear B1.
  zstep. replace (ph + 2 * n + -2) with (ph + 2 * (n - 1)) in * by lia.
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegs m (ph + 2 * (n - 1)) [C2 (Z_to_bv 64 (fh (n - 1)))]).
  { eapply cell_rw_C2_inP; [| exact (wr_at_transport psegs m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  remember (ph + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
  (* lhu ; subw ; sltu ; addi ; and ; addiw ; sh ; bnez *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_smallP (fh (n - 1))) in * by lia. rewrite (unsigned_lit (fh (n - 1))) in * by lia.
  rewrite (slide_word (fh (n - 1)) ws) in * by lia. rewrite (swrap_dec n) in * by lia.
  zstep. zstep. name_mem m2.
  pose proof (slid_range ws (fh (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegs m2 ph 2 2 hs (fun i => if i <? n - 1 then fh i else slid ws (fh i))).
  { subst pa. eapply slide_cells_step; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cell; eassumption]. }
  destruct (Z.eq_dec n 1) as [E1|N1].
  - ubf B2. try clear B2. eapply KX; [eassumption | eassumption | eassumption |].
    apply slide_cells_all. replace 0 with (n - 1) by lia. exact C'.
  - ubt B2. try clear B2. subst pa.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) Q m0 m2 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              s ws hs ph (n - 1) fh); first [reflexivity | lia | eassumption].
Qed.

(** + 0x90: the prev loop, n entries still to slide. zlib 1.4 (                 , read in the 1.4 UBSan ELF at
    deflate_stored+0x23c .. deflate_stored+0x264): a0 keeps the state for the store of slid after the loop, so the loop runs on a2 = &prev[n],
    a3 = prev's alignment bit, a4 = 3, a5 = n (1.3.1: a0, a2, a3, a4), and leaves at + 0xbc (the offset map had
    written + 0xcc, the ret) *)
Lemma sh_loop2 : forall (K : nat) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws pp n : Z) (fp : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= ws -> 1 <= ws <= 32768 -> 0 < pp -> pp mod 2 = 0 -> pp + 2 * ws <= 2^47 ->
  (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) ->
  mem_inv psegs m -> munch [(pp, pp + 2 * ws)] m0 m -> wmono psegs m0 m -> wr_at psegs m0 pp (2 * ws) ->
  MemRel.cells psegs m pp 2 2 ws (fun i => if i <? n then fp i else slid ws (fp i)) ->
  (forall (m1 : mem) (a2' a5' a6' a7' : word),
     mem_inv psegs m1 -> munch [(pp, pp + 2 * ws)] m0 m1 -> wmono psegs m0 m1 ->
     MemRel.cells psegs m1 pp 2 2 ws (fun i => slid ws (fp i)) ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) a2' (Z_to_bv 64 0) (Z_to_bv 64 3) a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_slide_hash + 0xbc))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) (Z_to_bv 64 (pp + 2 * n)) (Z_to_bv 64 0)
             (Z_to_bv 64 3) (Z_to_bv 64 n) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_slide_hash + 0x90))) fc None m (seg_rom psegs)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros Q m0 m F fc ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws pp n fp
    HK HN WSR PP0 PP2 PPH FR MI MU WM WR C KX.
  (* bltu (p >= 3) ; bnez (alignment) ; addi -2 *)
  zstep. ubf B0. try clear B0. zstep. ubf B1. try clear B1.
  zstep. replace (pp + 2 * n + -2) with (pp + 2 * (n - 1)) in * by lia.
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegs m (pp + 2 * (n - 1)) [C2 (Z_to_bv 64 (fp (n - 1)))]).
  { eapply cell_rw_C2_inP; [| exact (wr_at_transport psegs m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  remember (pp + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
  (* lhu ; subw ; sltu ; addi ; and ; addiw ; sh ; bnez *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_smallP (fp (n - 1))) in * by lia. rewrite (unsigned_lit (fp (n - 1))) in * by lia.
  rewrite (slide_word (fp (n - 1)) ws) in * by lia. rewrite (swrap_dec n) in * by lia.
  zstep. zstep. name_mem m2.
  pose proof (slid_range ws (fp (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegs m2 pp 2 2 ws (fun i => if i <? n - 1 then fp i else slid ws (fp i))).
  { subst pa. eapply slide_cells_step; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cell; eassumption]. }
  destruct (Z.eq_dec n 1) as [E1|N1].
  - ubf B2. try clear B2. eapply KX; [eassumption | eassumption | eassumption |].
    apply slide_cells_all. replace 0 with (n - 1) by lia. exact C'.
  - ubt B2. try clear B2. subst pa.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) Q m0 m2 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              s ws pp (n - 1) fp); first [reflexivity | lia | eassumption].
Qed.

(** slide_hash's contract: back at ra with a0 .. a7 clobbered, head[] and prev[] slid, nothing else written. zlib 1.4
    (                 , read in the 1.4 UBSan ELF at deflate_stored+0x268 .. deflate_stored+0x274): slide_hash ends with `s->slid = 1`, a 4-byte
    store at s + 5960 (`lui ; add ; li a1,1 ; sw a1,1864(a0)`); the contract takes those 4 bytes and returns the cell *)
Definition slide_post (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph pp : Z) (fh fp : Z -> Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (a0' a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (s + 5960, s + 5964)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ MemRel.cells psegs m' ph 2 2 hs (fun i => slid ws (fh i))
    /\ MemRel.cells psegs m' pp 2 2 ws (fun i => slid ws (fp i))
    /\ rw_cells psegs m' (s + 5960) [C4 (Z_to_bv 64 1)].

Lemma slide_hash_spec : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph pp : Z) (fh fp : Z -> Z) (jsl : list byte),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] -> 1 <= ws <= 32768 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs <= 65536 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__prev) [C8 (Z_to_bv 64 pp)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^47 -> 0 < pp -> pp mod 2 = 0 -> pp + 2 * ws <= 2^47 ->
  (ph + 2 * hs <= pp \/ pp + 2 * ws <= ph) -> (s + 5968 <= ph \/ ph + 2 * hs <= s) ->
  (s + 5968 <= pp \/ pp + 2 * ws <= s) ->
  MemRel.cells psegs m ph 2 2 hs fh -> (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) -> wr_at psegs m ph (2 * hs) ->
  MemRel.cells psegs m pp 2 2 ws fp -> (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) -> wr_at psegs m pp (2 * ws) ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  bv_unsigned ra mod 2 = 0 ->
  evt psegs (slide_post F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph pp fh fp m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_slide_hash) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsRawU ()) [] "#6Epp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=g01:_Q!t=$5gS1>!t4$!t+&?O1S1@Q1:O2!sh'!t0$AO1S1BQ1:!s%zg002]S1CQ!s%4!u,%!s2/g00DoS1DQ1<O1S1Eg01;KS1Fg004AS1GfXO2g00R1S1Hg00@;S1If8O2S1Jg00?_S1Kg00@YS1Lf9g01<OS1Mg005IS1N!v'/OQ1NQ!v>&>!s<+PO1S1QO1S1RO2S1SO2Q1MQ!sS&!wP$TO2S1U!tS$JCS1VQ1Cg01<lS1Wf:!sM$!x-$XO2Q1IO3g003;S1YQ1Gf\Q1Lf;Q!tV&!s%+!w]$ZO1S1[!tS%\O1S1]!t1$6LS1^g006lS1_g01=LS1`g00BXS1aQ19f:O2O1g00;NS1bQ1_O1O3O4g00;nS1cQ1K!t=$3O1f;O2S1dQ1K!tQ6!s%2!u_$eO1S1fO1S1gO1!tg%h!s/'iO1S1jO2O2Q!uQ%^Q1Lf=!s~->Q16!sT'kO1S1lO2Q1^Q1_Q1`Q!u2%;O2O1Q!u,-Q!u$1<O2Q1Kf<!s}'i!su%m!tF-`Q1Lf?!uF1>!s%'!xB&nO1S1oO1S1p!s7%qO1S1r!t^'g00ASS1s!tc&<!tc1S1tO4!t;&aQ1Lf@!v[4!t-$uO1S1v!t-%wO1S1xO2Q!sb%HQ1If>O2Q!yC$Q1Wf?Q1O!y6&!uf$Lf@g00A6S1yQ1OfA!uW%!z6+!uG+!y@$zO1S1{O1S1|O1S1}O2S1~O2!t6&@!t6/A!t64BQ!t1%EO2S20O2Q1~!y~$QWS21!sJ&DQ20O2fC!wD$Q1LfC!s[&FO2S22O2fD!to$!sW+H!v14>!s+-{O1S23O1S24O1S25!y+%!y2&26O2fE!t8+EQ!t-$H!t-1IQ!sM4!t_%!sN$fIO2O2g01>QS27Q1GfkfGQ1Og0096S28Q28g009US29!tA%:fHfEO7!vB$!z-%If0O2S2;Q1Hf0fJ!wE%!sA'Hf1O1!v~$!s1%!w_-6O1O2S2<O2O2!#4m$i201ipB1120g01?US2=Q1GfmfI!u%&JO2O4Q!tv%nfIQ1OQ2:fLfG!t_+!tU'N!tU1J!tU,!s1$Q!tE/!t@%Q!t;%pfK!t;&NO2O4g01@WS2>Q1GfqQ1LfP!|=42Q!w]%S2?!w`,@!|/-81S2AQ!vj$Q2:O1S2BO1S2CfIO2!}w1!z9&g00m6S2DQ19foO2!zF,g00H:S2EQ1:g01A]S2F!}/&RO2S2Gg01BeS2HQ11!tl$PO1S2IO1S2Jg00ifS2KQ2J!u8$nO1S2Lg00jIS2MQ2JQ2LO2O3S2NO2S2OO2S2PQ1:!tc$:f0!t6%g01CMS2QfS!sU%2S2RO3i211bpB0121Q2EQ1CfR!u?$V!sf$aQ19Q2Qf0!sY&Q!sY%21z!sY$2g00McS2S!sS0R!t-+TO2Q!v%$Q2GO2S2Ug01CkS2VfRg01E>S2W!s0$FES2XfO!vK&!xd$!s0+!s;$S2Y!s4'WfQ!s9$!xp-000g01G6S2Z!z_$!vo$[!~v%!se&\!se'RO!#37%Q1S!si1S2]Q2Yg00GBS2^g01G^S2_!sw%f1O3pB0!{N$32Ha!ut$3S2`Q2YQ2^!t''!sx/!sF$aQ2XfUQ!#;[$!uN$U!uN,XO2S2b!uN,W!s9$!tc1Q!uI&}O2S2cQ!u>,}!u>,~!u>3d!td&!u4&}!u4,!u-'e!u-1~!u-3f!tF'TO2S2g!tF-T!tF,UO2S2h!tI1i!tI1T!tI5j!tI1U!tI3kQ2X!yK%fxO2S2l!y+-Q2lO2Q!xz-!sO&z!|w&!vZ3XfW!yj/W!sc1fY!s[71CQ1bg00RMS2mO1Q1DQ2mO1g00XUS2nQ1Cf1O2S2og00YQS2pQ1C!sE$YoS2qg00ZSS2r!s;'[>S2sg00[]S2tQ2tg00\=S2ug00^IS2vQ!sQ&Q2sQ!sG$Q!sB%mS2wQ1Cg00`bS2x!s1%_XS2y!to$3O2S2zg01HBS2{!sD%ahS2|!sD$!{X$}Q11Q1QO1S2~O3O3g00bkS30Q!sV$Q2}Q19O3S31O4g00bKS32O7g00cRS33Q2tO1Q2q!tm7Q!u+9Q!u#$Q!tQ&IO2S34g01HeS35Q2zO4Q32O7S36Q!t,&g00]AS37!t2U34Q30!sz/8!tbBzQ35Q31!sV&O7S39O8O8g00d4!s^,uO2S3:g00dVS3;f0f2Q2Sg00eHS3<g00ehS3=O2S3>Q1VQ!s9$fHf0f2O2Q3=O3dg00g4!uu%f1O3S3?O4S3@i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!|?$!#;b$KQ1Lf0Q!#Hd$U!}8'!zF$3A!#;p+2O2S3BQ1Hf!sM%!{@1!|o$7f0f]fSfTO3i287__arith!tG$8i297__sat12!s7$9i2:!s7&3!s7$:i2;!s7&4!s7$;i2<!s7&5!s7$<i2=!s7&6!s7$=i2>!s7&7!s7$>i2?!s7&8!s7$?i2@!s7&9!s7$@i2A!s7%20!s7$Ai2B!s7&1!s7$BO2O2O6!#:C1Q2U!#:D'TO3e!sE5g01ILS3C!s7$!~X$!sR22P!s5%g01J2S3Dg01JZS3EQ2Gg01KFS3FQ2J!se$NO3S3GO3S3Hg01L1S3IQ2GQ2J!sA$!tk+3HQ2TQ1:eO3g01M;S3JQ1Gg01NHS3Kfsfrfqfpfofnfmflfkfjfifaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMftOQS3Lg01O_S3M!sq5!#?H%SO2S3Nfhfgfffefdfcfb!t4?OOf!#J4%!#LG0>!#FY&!#Fk-!s2+o!#F],3OO1S3PO1S3Q!#Fv-O!zr$RfrQ33Q1:O1S3Sftg01PaS3TQ1GO1Q2KQ1A!#Iv,!t;2>!#H40>!s87u!tS%U!s,%V!tP21S3W!s95XQ2MQ1AQ3XO2O3S3Yg01QjS3ZQ3E!tb$!#Lo$zO1S3[!sR$!s7$!sq$2O3!sI-ZO1S3\!sI-V!sI'NO4S3]!sK$4O1S3^g01RVS3_g01SXS3`!yJ$!s+?g01TE!vX&ag01U2S3bQ1:fTO2Q3aO4S3cQ!s8%dO2S3d!s;$!s8&kO2S3e!su'a!s<&\O2S3f!sc&g!sS+oO2S3h!tP1!sY'`!t;+i!s8%Q2RO2!sL3XO2S3j!sO&kO4!t%+qO2S3l!uY7!sa'b!t/+m!s8&iO2S3n!sN3ZO2S3o!sQ&p!t/+mO2S3q!t%9^O2S3r!sY&s!s;&fO2S3t!sQ3VO2S3u!sQ&vO4S3w!u<%S!wk=!sb'c!u8+x!s8&jO2S3y!sN3[O2S3z!sQ&{!u8+nO2S3|!t%9_O2S3}!sY&~!s;&gO2S40!sQ3WO2S41!sQ%42O4O4S43!sB&pO2S44!u:?a!u:'45!s8%Q3N!xU5YO2S46!sO&7!u8+lO2S48!t#9]O2S49!sY&:!s;&eO2S4;!sQ3UO2S4<!sQ&=O4!s$%S4>!#4Q5!#4<,3QO1S4?O1S4@O1S4A!~G+4BO2S4CfrQ3SftQ!#3|%O7Q2SQ1;Q1BO1S4D!tL$BQ3!uS$EO2Q1VQ4Dg01UTS4FQ1GQ3RO2Q4EO3dQ2SQ3<g01VVS4GO2S4H!#>`&1W6S4IQ3YO1Q4G!sR&1;g01X6S4Jg01XVS4KQ1CO2S4LO1S4MQ3bQ4Lg01YBS4NQ!sD$Q3]Q3^O4O2S4O!t\&Mg01YbS4P!t,&OO3dg01ZSS4QQ!#b^%1[]S4Rg01\eS4SQ3_!zw=!s+$4=Q4;!#39$48Q4:O4S4TQ!y<+!xv'f0O2S4UQ47!~4-rO2S4VQ43!|0E!#4D$S4WQ3eQ!#3z$!#3p'!#3X%fhO2S4XQ3kO4S4YO4Q!#382!~x&!#;&%TO2O2Q!~b%qQ!}_%S4ZO4ftQ4CfsQ3Sfu!x\,O2i2C1tpB012CQ3DQ3EQ3NQ3GO3Q2Rf0O5Q3J!xU$LQ!z&$!yH4!#:F92!#:U3!#::-!s88!s%'2I!za'[O1S4\O1S4]!zv,^!#:R2!s$3S4_!#:b%4_O2O3S4`g01]lS4ag01^X!#:A%!#:\-!s{$!#:\,I!sA-\!sA,2~!#>G2!tz'!tF%bQ2MQ2~Q4b!tF%cO4S4dQ3^Q3_!v]%3<!zN%_JS4eg01_hS4fQ19Q2R!}}'IO2S4gO3O1S4h!#?e9!#>/,3OO1S4iO1S4j!tT%kO1S4l!td,mO2S4n!sp6!~l/oO2S4pn010!s#$20000S4q!~}8!~u+4`O2S4r!~u'Q!~p%4CO2Q4rO3dQ!~`'Q4IQ4`!~[/!~>'Q!~9+!vG$!~9%s!~9'Q4P!s^&s!~4%`US4t!}9$RQ!~#;!}`7!#Z5+T!#Z5&4uO2!}p'!}f-!|:%f0!|98D1y!|9$D!x7%Q4eQ!x,'g01a_S4vO3O1g01bDS4wQ19Q4CQ3F!yP$9Q4cO3O3Q!s?+!tc%3^O2S4xO3!wD-101Q4qg01biS4yQ4hQ4BQ4mQ4oQ3^!yy$cQ2S!vU$!xM$z!s4'oO2O9O4Q4hQ3<!#78$!#4T${!wP'!u%'4uQ!y}%f0O3!uF$!sF1!vP+V!vP+|!sX-g01d7S4}!~{$Kfwfvfuft!#IA1!#H3E!#IA%xOQ!#7=D3kQ4X!#7=$3hQ3i!#6r'sO2S4~!xb'W!xb3W!u8'50O2Q3g!#7T,uO2S51!#7F9t!#7F$52Q3qQ3s!#6{/mQ3yQ3pO4O4S5!#8:D40!sr&4Q3|Q3~!z3%!sE&xQ3eQ3{!te-tO2S55!sq:!#:8$S56!#8H/WO2O2Q4:O4!{e1n!{K$S5!{P$O4fw!zz%f1Q4nQ!~Q3fvQ3Sfx!{\-3i2E2B!#S=$Ef1!y<<!#Q+'!#4j%58Q3=!y=$e8S59Q!y@+!y>7l!y>LPfw!y@G42!w8'!w59!vV$4|O2!w='!w3256!#>7&Q44Q!vZ%!xP,53Q!z++!t>&!z20fV!#<t$!#=h%4Y!wA&vQ4nfuQ3Sfw!w$/!}r&1IO!#qr'I!#gW%4gO2S5:O3S5;dS5<Q5;!#hn$Q5:!sO$!wT&g01eWS5=!s]&!w\+X!w\$S5>!{e%?f0O2O1S5@!wc$!#i4$f1!#oh$6!xJ,!so+!|?$1I!s[%A!x@&0DSS5B!tS$?!tS/Q5=f0!sT+C!t1/0Q5>Q2VQ5>g01f4!tf$Q2gQ2iQ2jQ2kQ1bQ!#bF1Y3S5D!#]&%!#b<$Q!#^d]|Q1C!v&&EO!#^?$!s^A5E!#^l1Q3:Q3@!#]T$!#]H$!#]?$!#\g'!t,$Q1HQ2L!#\f%f0!#\A&F6__sat!s6%Fi2G!s6%!#Zg$GO3O2S5F!wH25>!vj+G!|Z'g@S5H!wn1QfY!tH&IO2S5IO1S5J!sV$!sN&!sK%Z!sK/KQ4GO3!#fi&!sL%I!s:$S5L!t,-KO1S5M!x7&1!#mw$g[Q5IO1f0O4Q5L!xn$!#vG$!t;&f1f0O2S5N!sv$g01h<S5O!{?%f2f1O3S5P!$-0'5QQ!sC+1f0O3S5RO1!ss,2f1O2S5S!tk&T!u&&5T!s],3f2O3S5U!sz'g01hU!tT%f1n20!#57&12!s-%!#kJ$Di2H1x!s1$HS5!}+%CQ5QpB112D!s+$HS5Wf0Q2Qf[!yQ&X!#cZ&5Y!tN+Q!s<$O3S5ZO1f0g01i6f\Q2X!#jw%S5[!#bw%Y!#k?1[!#k?5S5\Q2[Q2]Q2`Q!#pG$_!#p2$5]!sm&_O2Q!#p?-a!#p?5S5^Q2cQ2dQ2eQ2f!|y0!#mo&p+01CO2S5_!tv&`!sz&5_!#mu6p+01EO2S5a!u,8bQ2Xf!sA%S5!#ea&aO2S5d!uk0c!sd8e!wF$!~b1Q2o!~X+!#kJ9!#je+Q38O8S5f!}\;!#gm$S5g!t7$H!#~2&5h!tx&!y|$i!#gI-S5jf0fgf^O!#g-$!#e~$!#es$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!tS%A!s+$BQ5[Q!xH25]Q!wk>5`Q5bQ5cQ!v9&C!v?6g00X7S5kQ1CQ!#qI$2O2S5lf1Q!s;/3O2S5mf3Q!#6M%O4O4!vwC!#oZV!#6h%!#qQ$!$6#%2S5n!#6@%S5oQ!#pa^!#7o-!{w%p!#7o&!xr/O8!t4d5!u;'?O2S5q!u6+r!t$`2zg00`;S5sQ34!sz+t!t|f!w%-u!su+5tO!v+$O8!{yAi2I4__x2!s4$Ii2J4__x!#=M$J!z8,5iQ2bQ3B!}l/!|U&!yu$v!#8-&!$33%!s@$4O2S5w!s@&4!s@$!sf/!s+2127!s+$I!s+$Jf0fdfgQ1Wfg!x]$f7fUf\f^O7!}DeO3O!#<h$Ei2K1H!s1$K!s7%!s+4KO!v9%E!#:2&8Q4GO3Q!#Bj:5@!#<J%!#B965A!sc&!#At35C!s]/0Q5>Q!#>O,5G!s^&!#>:&5J!s7%!s4&K!#=9,!s:'I!s:$S5x!s7'M!#>3,g01jB!#=^,xQ!#=^2N!#?%$5P!#7I&yQ5R!sC'S!t&&z!tA&5zQ5U!t$,d!#<l>i2L1m!u^$Li2M1n!s1$MS5{!z%'y!xo$L!s+$MS5|Q5YQ5ZQ!$2R&kDS5}!#H6%\O2S5~Q2HQ2JQ!$28%lQ!$2'$1lO2O3S60O2S61O2S62Q!$2'%;!#mP$63!s1$EQ63g01lLS64Q1Gf~f0Q2C!#NI&g01mQS65Q1A!$2\$n<S66!s1&eS67Q1Ag01oCS68f0O1O4O3S69O2S6:Q3Si2N2bsn10112H00021112N00!t''20CS6;!uE&[O2S6<O1S6=O2S6>!x~&1S6?!uu%!#Zc&Lf\Q61O2O2Q!sA&;Q1EO1S6@!t#$Eg021DS6A!$Ac+ZO2S6BO1S6CO1O2Q6@Q1VQ!uy-f0Q!u$$!tz5S6DQ6>O3i2O1o!t`$O!t]&6;Q!sz%!tk%!sv$4UQ!u0,Q2SQ6!#k0%Q6EO2S6FO2Q!vm'Q!vh$Q!vc$Q68g022IS6G!s{$!vi%g023IS6H!s9%6Q!wi%}!v#/1lO2S6IO2S6J!x#$g024VS6K!sP%6I!$Df%6C!$Bu,6LQ29Q6CQ2CQ6JfN!#im&_O1!t|$_Q6CO2S6M!#NR%!sA%g025dS6NQ!se$O2Q6MO3e!$%V$OiS6OQ2!s\$P!v&$OQ2Cg026jS6QQ!w=$3eg027nS6R!xk%8JS6SQ1LQ6Ig00J]S6TQ29O!zl$UO1Q6Jg029IS6VQ6IQ6Ug02:TS6WQ1C!s7$IQ6U!#PL%6IO2Q6R!s1$U!s@$!$9x$!v@$LQ1lQ!t&+O2!sq%;2S6X!v_$!sB+3O4O4O6!s-$<O6!w,+!#Ou&~O2S6Y!z:&S6Zg02;US6[!zN'6!yk2!wv+6Z!|b%!yy:Q6F!$#f%!sc82!scG!#_=$5~Q!$$,'60O3S6\O3S6]g02<gS6^Q5~Q2J!sA$!t|'g02>2S6_!t;&]Q2C!tO$9!{&$NS6`O5S6a!tr0!s5$Q63eO3!#j@&Kf}f|f{fzfyfx!#^O,!$$\$!$#\F~OQ!#W~A3sQ3|!#W~$51Q52!#[w'yO2S6b!sR1aQ3y!#[q$6c!#^Q2]!#ZM%O2Q3m!#\g,{O2S6d!tH7aQ48!st&eQ4~Q4W!s[+wO2S6f!sU4!#`9$S6gQ44Q3iO4S6hO4O4S6i!#p$Bq!sa&jQ55Q56O4S6k!t;&xO2S6l!sX4n!sX&mQ3lQ45O4S6nO4S6o!s]&zO2S6p!t=:e!sc&q!#Zd/]O2S6rO2S6sQ3xO4S6t!ss&vO2S6u!sg&5!#bl$~!uQ%vO4O4f}Q4pf|Q3Sf~!#p7D!s%/!#pC=!s+%k!#n/,6wO!#o`/O1S6x!s95y!#ou%6y!#;X$zg02?@S6{g02?lS6|Q4G!$'>+2IO1S6}!#oh+!sy$!s_$~!#pI&!$'\,!tR$2O3Q60O5S70!#oT%!v9%!xW56kQ!x'+6mQ6>!wr$O4Q6pQ!vZ+!#3|%!$K+04@O1S7!uO,2S72!w%2O7S73!#n`/6zO2S74!#n`2pO2Q74!#n`26z!#n`@!uS$O4O2S75!#n`-!s^$75O3dg02@XS76!~n$!tb%f~!#4G%6rQ6\O3Q2CQ6`Q6=Q!#o+%Jg02AiS77Q1=O2S78Q4NQ!s4$g02BRS79g02C;S7:!w8$:Q6~f0!|K=!s+%~!zQ$aO4Q6uQ5!v~&!w<&q!~j3^!~j-x!~j-|O2S7;Q6oO4S7<!}iC!#4E$S7=!#4H&S7>Q!#4A'6cQ4V!#3q%S7?Q!#3j16e!}00^O2S7@O2S7AQ4WO4S7BQ6fQ6hO4S7CO4O4O5!vw+4pQ4xO3f}Q3SO5p+01@O4!#I+%H!#s/%73O2S7Df0g02CkS7EQ7DO1O;!#@V&!#r+$!#hq&~!#7p7l!#7pJ!tQ%QS7F!{p,!v^5!v<3U!#7/&6dQ!uZ%f~Q72!uM$!sx$!#gY-!#B<&!u4$5}Q6r!#G'0r!#G'&r!}p$7GO2S7HO2S7IQ!#C0'!#<V0!t2$f0!$TT&!s%%CO1S7JO1S7KO1S7LO1S7M!y7'!#CD,9Q!#F|&S7NO2S7O!#=@10!#Ft,Q6<O2S7P!#F]'7Q!#F]2]Q7!$Zc$!sA%!#FU&Q6AQ1s!#EJ$7R!#FF;!tL:S7SQ!tD+!#FA'BQ!#F9-!td,!#F90BO2S7TO2!uj2g00HXS7U!#F0'g02E4S7V!#F-0~!uP/1rO2S7WO2S7XQ!vl$!#F%$~Q7W!#F%%7R!#F%,7YQ29Q7RQ7MQ7XfM!#F%47RO2S7Z!#F%/Q6NQ!s`$O2Q7Z!#E|$Q6OQ7MO2S7[!#Ew%7MQ6QQ!vi$3eQ6R!ub$SQ1LQ7W!#D_+S7\O1Q7XQ6VQ7WQ7\Q!#EY$7W!s5&!#EY$7W!#EY'7\!sg$!#EY&]Q1LQ1r!#EY/7\Q6X!v,$!#ETJ6rO2!y-&S7]Q6[!y='!#EL9~Q7]!w#%!zM;7T!#EL;~Q7I!scG!#8''!#EL'7GO3S7^O3S7_Q6^!}R$J!s<$!tw+!#EB$~Q7_Q7MQ1EQ7N!#EB%7`O5S7a!th0!s5$!#EB/7F!#3]J!z}%5~O2S7b!#6~'c!#3kC!#@<E!$Da1!#@E-!s++q!#?n,7d!#@%37e!s95f!#@<%7f!#4i$gQ6{g02F9S7hQ3=!$DO,uO1S7i!#?q+!st$!sZ$j!#@75!tM$2O3Q7GO5S7k!#@7/!vf/!v<%!s2&BQ!#FW'6gQ7PQ3iO!$<'%!~4,!$/z,!#@/0l!#7d6S7m!#@2/7gO2S7n!#@217!|2$n!#@227g!#@2Ak!#@2'o!#@2-!s^$7oO3dQ!#@,/!tj%!{'%7@Q7^O3Q7MQ7`!#;Z&RQ!#?x,Q79Q!#?n'7j!#?nDiQ44!#?n%fQ6g!#:|$!vm&e!#?n2_!#?n+4W!zg%p!#?q%}O2S7qQ7?O4S7r!#?qB!#A1$S7s!#A4&S7tQ6pQ6tO4S7uQ7;!sY06j!#?c/_O2S7vO2S7w!#KA$7xQ6lQ6n!xg&5!vR02!#?c$~!#?c'A!#?c4mO2S7yf0Q7EQ7y!#?^+g02FeS7zQ5~Q2DQ11!$h~$7{Q2KQ7{!yo$3O1Q2M!s4-!{H%|O2S7!v4$~Q1!$hq32GmS80f]!sZ,S8!s'$2!#>y/Cf\!#b`%!wM+80f0!t8-2S83Q!s\+2Q!$hr-80f\!sQ14O2Q6YQ2Vf\Q2W!#u[$[!$aq-[!#uX1]!$bN7!#uU0!#u5$Q5d!#uK/c!$fd7!#uH<!#td%!#u8&a!#u8:GO!$d2:c!u?/cO2S85!uB0e!$d5;!#u+S!$$uU!#o~%!x],6!$`k087!$`kD!#pl'mO2!s^+8O7S89!#pq+9!#mgBQ1C!$|v10O2S8:Q1Kf0!t&$S8;O2S8<Q1cQ5iQ1Hf1!$%g%S8=!#l~-f0fgfZ!#v~fO!$^%480Q6Y!z~/Q84!$^-2!sJ%7}!sE47~!s5&3Dg02HMS8>Q5~Q65!}_$9Q7|O3S8?O3S8@g02I9S8AQ5~Q7|!tV-8@Q84!$]l$!#\2'!#HT$!#KG6m!#KGJ!#43$!#\8&!#6+-!#5Q-!#5'$!#5W%mQ7b!#T7%O4S8BO4!#5:$7lf~!#:_%AQ!$\GL!#Wb4!s%+zO1S8CO1S8DO1S8EO1O1S8F!#>?,8G!#>R38H!#>R%8HO2O3S8Ig02JCS8JQ8>!#>O&R!#>%+!si$!$H]+!#Ws-8D!#6@%8KQ7|O4S8L!#>G/!v;&pQ7!$XF&!#B/78!#^w+O4Q3SQ!vR,!#Wc5!#Wf$?O1S8MO1S8N!#>b,8O!w%5!$GM18IO2S8P!#>_2lO2Q8P!#>_28I!#>_@!uf$O4O2S8Q!#>_-!s^$8Q!su$!$RV%!$GK>!s+/45Q3l!#=|%lQ6mO4!y},!#<J0Q2Qf`!#=|+56!z-%R!#=|%~O2S8!zk+t!#WZ/4U!#WC%O!$AaC!#?X$S8T!#?[&S8UQ6dQ7BO4!xF,!t4&=!#>:/`O2S8VO2!#Wg$8W!xi06s!xa+S8X!x^%AQ8O!#Cf%!x2$B!$Ig-pB!$Ru&8>Q6rQ8?O3Q82f0O5!#>?'JoS8YQ82!#Hr$8ZQ!#=d2Q1LQ80f^!#8'-[f]!#6,$\!#SJ'8]!#SJ1Q81Q6Y!sM%^Q!sE7f\!sD%_!sD$SQ1:Q8_O2Q8^g02L6S8`f\Q8!#lE%!#NI0!{f$!t+'aQ6[!t<+!#53'aQ8_!#6/+8Z!s5&3Dg02MJS8b!uk&3S8cg02N6S8d!u~'!sl,cQ8_!#5y5A!#5~:n!#5~J!ws$!#k618RQ!z=;!{'/8[O2S8e!#^m'!~`&!y$C!#67<>!#676!#M~-!s>+v!#5j+f!#5}4g!s95h!#68&h!#5L$ig02O?S8jQ8b!#686g!#68/!sA0f!sA0!#N7'7i!t$%kO4S8l!#6K5!vtD8\!vi<!#Mw4!#6;+S8mO2S8n!}5:!#6A0iO2S8o!#6A18OO2Q8o!#6A3i!#6AAl!#6A'p!#6A/iO1Q8p!#6AV3mQ4V!#6A%bQ6c!#4W-!#4Q0Q2Qfa!#6A,!$h\$8!vj&!v&$O2S8r!wC'U!#N0/4U!#Mq%!#6DC!#7x%S8s!#7{&S8tQ7;Q7xO4!x?,!tq&s!#6D/aO2S8uO2S8v!#hK47A!xZ+S8w!xW%BQ!x5%A!x5&C!#6D9bQ8eQ6rO3Q8\!#6D'CQ1yf^!%;],!#5{%xO2S8yQ1C!#fW'!t9$!#3E=o!#3EJ!tr$OQS8z!{S4qQ!wB;!x3/1Lf0f^O!#RK-!{a&!v0F!#NK'X!#MW%!#K[%]!#Mt1_!#MtE!#M^$Q85!#Mt/e!#MtCZ!w32{!%4K,!s<,|!%4S%8x!$C718}!%4P0!#JH%!%4U28~!%4U/!sm0123S90!$Ep;IO2S91!#O[-91!#O[:KO2S9!#O^:g!$Ej$9!%FA$IfgO2S94!w/0i!$Ej695Q1!$BT6!$B:%!$BE$!$B0&S96!#O|+!#Nf?xQ!$>J&aES97!s4$}Q5nO3O3S98Q5s!sJ&!sB%5n!%3p,1!w_%3O3Q2zO3!#OJ%!#O5@!s+$IS99!uD'!$LY$Lf0!%Ck%1O2S9:O2S9;Q1LQ1yf1!wo$f0O2O3!$=/-S9<f0fkfj!#O8fi2P!%-L%!ss%Pi2Q!s7&!%05$Q!ty,]!ty&!}#$Q1LQ8yf]O2!$<7'1Lf^!sI&_O2O2S9=!#3=2C!#3B@p!#3BJp+01D!$c2GxQ4~!#8`%pQ6q!#6s-!#6m0Q2Qfb!#8`,!#6Y$9>!#8`+AO2S9?!#4D&t!#Hl:f0O2S9@O2S9A!#Hj%!#H;D!#:T$S9B!#:W-8WO4!#5^+!tF&T!t:0bO2S9CO2S9D!#Hr$9E!#6+/7w!#5n'S9F!#5k$C!#5k%B!#5k%D!#5k5!#DT$8z!tJ1!#7<H9=O2S9G!#795S9H!#7<?Q!$ttG!#Ct1!#j\:!s%%ZO1S9IO1S9JO1O1S9K!#C^,9L!#Cq2!s$3S9M!#D%%9MO2O3S9NQ4ag02OkS9O!#Cf5!sy$!#Cf51NQ!tI$!$tr523!t:'PQ!$th$9P!t:%QO4S9R!#D;%!vZ'!$tk%2P]S9S!w6$GQ7@O3S9TQ!$sg5!#Cu$MO1S9U!uL,VO2S9W!$so19X!w\8!#D319NO2S9Y!#D32nO2Q9Y!#D329N!#D3@!uT$O4O2S9Z!#D3-!s^$9Z!su$!$sp<9>Q!}GFQ1Lf_!#4G%`!~=%S9[!#S?'!z]%!|'+f0!|&;!#Ay$!$s{&9T!#i2%8n!$sa+9Q!$sa,8nQ!$sV59XQ4yQ9TQ8mQ4mQ9V!$sQ%9QQ!$sF'9V!$sF%9T!vf$!$s<&!x^&[Q7vO3!$s70!sA%!uf+a!uf&b!ud%\O2S9]Q8u!s]&!#7:-Fp+01E!uc$p!#7I>!%=u8!#7I5p+01G!#7CF52Q6!%4?$Q7qQ7=!$%H&!tP$O2S9^!xV'B!#7P2e!#7P+6cO4!s`/DO2S9!tI8aQ55!#6f%`Q6dQ6eO4S9a!#5',T!yN3b!vf&c!vf%!vm$Q6g!#7{G5!%4Y%9cQ7;Q6jO4!zl-!#Ia0!t,$Q6m!u@1CO2S9!$>D:!#:t$S9!$1i0eO2S9fO2!#;149D!#:r%O4!{P%FQ!$t0,!~j3!y&$!{j&G!#8n-i2R2B1pB112R!$t6'!z;2`!vS&a!wh&8VO3S9g!$R%%9!z<0!z7Fz!z7Kf^!uN$!z9H6!we'!wbCQ2Qfd!z+-!wj%!w]29e!#?E=9]!#?6'!yJ5!z=%9EO4Q!{U+!s@&!{[0fd!{S+!#R2/8v!#Qs%!xE'EQ4n!vr$!x+&F!x+/!#C0%!#\l$9]O2S9h!#Ee%3<g02QJS9if0!sG'!z?$jO2S9k!$sM09\Q2V!s+$WQ9\!$dO%!#M&1!$[w$Q94!#M&/i!#sxQ!#Jo%!#KC&2!#KC:M!#sx;i!#OC-i!#OC1k!s[6p-0p-!%t}%!s%-^Q2mg00TNS9lg00U:S9m!%WS$SeS9n!vv$!vO$oQ!s?&18MS9p!s1%96!sk$OO2S9qQ!sU&BO2S9rO3S9s!s9'9O2S9t!%X2%UcS9uO2!#Lj&O3S9v!#Lo7!$h6,4O2S9wf3!s5&5O2S9xO4O4S9y!$h>C!$ejKnO2S9!#um'9{!$dn_98Q!%Zi/1Q1|!ud%|!t0+}!t0C!$nC,!#x_m!#xO$!$fY+9~g00]eS:0!s[7f7O6S:1O7S:2!t\~!$j&':3Q!tW:8O6S:4O7S:5!$kOl!%w3%2S:6!tP+!$le,!$~U[98O!$~JF98!$~J1O8S:!$j|%!$k$D!#T0$!s+$Ji2S4__x4!s4$Si2T4__x5!s4$Ti2U4__p!%]H$Ui2V4__p!#D%$VS:9!~{95wQ1KQ1Lf1!#;A%2O2S::O2S:;Q!%w~,!s=$<!#}o14O2S:=f8O2!s?27O2f:!sb+7O2S:>!%$v+1Lf6!t<&!sA$?O2S:@!sU%:@!%^r/S:A!#57/!s+7!$lg1!s+$S!s+$T!s+$U!s+$VS:Bf0Q1KfnQ1jO2Q1KfmQ1mO2fkfnfofmflfZf[f]f`fbffO=!#WJdO!vT$C!$kM'9iQ9\!#pP&u!sD%D!#?C%B!y?$jQ!#:r&Q9iQ1Lfc!vG&dO2!#YI$S:E!#:p/fbQ2VfbQ2WfbQ2Xfb!#9'-b!#9'1d!#aHEh!%p6-hO2S:F!#;N/j!#;NQ!#;/'LO2S:G!#;[-:G!#;[:N!#;[;j!uV/j!uV2l!#;[8Q!#;U3Q9l!#;2$Q!#;;&Q9p!s+$!#;%'!{j$HO3Q9tO3S:IO3Q!#:q0!#:n<5mf4Q9!%WK$!#:WA!#9wa!#aE&Q!#a@+qO3S:JO3S:KQ30Q!#:$'!#9}{!#7r<6O6S:L!tIE!$ym,39O8S:M!#5pT!#5h$!#5R$S:N!xd35v!#5>13O2S:!y`$~O2Q!#5135O2S:P!#4N$Q!#4v%!s:$R!%lW+5O2Q1Hf5!%lT5S:S!#4ZQUS:T!#4N'mO2flfnfpfmf[f\f^fafgO:!#4@jU!#4@/bfbO2S:V!%7Z%!vP%!$wn&9i!%6N%:W!sF&H!%5j$!u^'XQ1H!sI%!sX,!%63$:Y!$x4$:Z!}t&:ZQ1Hf3f!vJ+g02Qg!%6$CL!s+$MS:[!tk&:X!vP$!$x0&:\f0Q1Lfd!xH&e!u[%]fdf1O3S:^Q1HQ:]fdO2Q2X!$<V%S:_!x4&e!#3J1g!#l;6:`!#5}2k!%+s$:a!sm&k!%5l1m!%5l6:b!#6$G!tn$!$>n$S:d!#6'&c!#6':QO2S:!$>}6S:fQ2Xfm!sp&g!ty&mO2S:h!uk0o!sd8i!#>r$!#Jr=S9S:j!#60%7MO2S:k!#6Y,tQ9r!#65%O2S:l!#6z%!s/]!#6y&!s$1!#7/2!#7&&5!#pn+!#7A'9wf2Q!#Ju%:m!#Ju_!#6z$5q!#6z+!#ED%4O2S:nO3S:oO3S:pQ35!#Fy+!#5bAg00\]S:!#8Y^!%EB%6O2S:rO3S:sQ30Q!#Lb'!slG9!#9G,:6O3S:tO3S:u!$DB/!#7~D!u=W!t|%!vM,!sSAp!t`~!t`+p!v^N!vB%!u5+!t`E!#>?D!%8FD!#NP\:!#P-':vQ:1!#>dE!t9]!#N9&Q:4!#?tO!#?C99O6S:w!#M[+!s$%S:x!#>tYT!#>z$!#MF$i2W4__p!#H4$W!#5]<HQ1Lf3Q::O2f3O!&Cz,1!&Cz$5!#F%%Lf5!sK%!$JH$!sM+2!sM5!#:c$4O2S:yO2f2!sW1!#MO&5O2S:zO2f7!sa+7Q!sW$6!sW$1J!s%$!#@b/8O2S:{f;O2Q1cQ:{f=!sO$f@!#@97!s+>S:|!s5+!#N<I!s+$Wf0g02RGS:}Q1Kfr!#NG'q!$O>$:~fofpfqfrfsf;fYfZf[f^fafdfffjOA!#A6d!s+$R!s+$K!s2-R!#p1%!%9W&9g!%;n-!#bH,Q9k!%;n09\Q!#OG,:D!s^0!#O4,:E!s^0fbQ!#Bd,:V!%<<%!#BZ0:W!s=&Kf1!#Ak+S;0Q1Kf0f1!#BQ':Y!sO$S;!%Q8%Q;1Q1Kf!zQ$!s8%g02Rd!%QJD!s+$HS;2!tY&;!xP%!%QE&;3Q:^Q1KfdQ:]O2!$EZ'SDS;4Q4vQ9fO!%;''!$\=-TLS;5Q9iQ1IffO2O1O2S;6!$ER';7!$E3%4g!sd+Q;4!sg'ffO2S;8O2Q!sZ,!$Ed/!t&%5:!#f|&!sV$9!t6':Q!t-&CQ1I!wX&!sa1!#g^';8O2!s]%!t9,!u]%Cfe!sa8Q!%O/$!t8%;!s\0S!sQ6e!sQ'<O2Q;9Q2VfeQ2WfeQ:_Q!#E;1:aQ!#D^=:dQ:fQ:gQ:iQ:NQ:Tf0Q!|N$qfsfpf^f_!|F$j!#JTjO6!w#$VQ1IQ2W!s+$!%^}<Q!%^xl!%Kr'!#`}F!%^mO1IO2Q2h!%^e+!s+$F!s+$GO2O2S;=!$Jg';:Q;<O3eQ;4Q4g!yy$g02TiS;>!s6'O6Q4vg02V4S;?O6!$Kp$W:S;@!|%&3S;Ag02WfS;B!|<'!t/,AQ;<!$Kp5Jp+01Ip+01Hp+0!$|U$!#{?B!%os8!#t-5p+01K!%8CC6cQ6p!#sy$9^Q9BO4S;C!#x;+FO2S;D!s^1a!#{f&S;E!#tB2i!#tB+7=!#y-0HO2S;F!tW7aQ6!$E#%;GQ8rQ8TO4Q!#{s'9`!#{E2f!#;n%g!x7%!t#$IO2Q6eO4O4S;JO!#{KB6b!t>&KQ9?Q8sO4S;L!ty,EO2S;M!tN'!%:~/!tC'NQ6j!uV1GO2S;O!t>:!&7b%;P!sr0i!sr%QQ7!tP$R!#wg+!#|/';8!#{}%!uQ%S!#vM$JQ9W!yR$!#vM%K!$PVM!$P_=wO1S;TO1S;U!$393;!&=94;W!$3L%;WO2O3S;XQ8jQ;@!$v_&!&%;,;V!$PJ0!&%;,!t:$2O3Q8kO4S;Y!$P45!s+%;CQ!zI+!z8+;6!z%,;FQ!xj'!vG,!yL&!$P4,!$38+O2S;Z!vf8!$2|1;XO2S;[O!$2|09WO2Q;[!$2|2;X!$2|@!uY$O4O2S;\O!$2|,!s^$;\!$P1V6qQ6!&?,%9dQ9eO4S;]Q!zL+;PQ4U!y{$!zo/IO2S;!#}t&;LQ!{X:Q1Lfg!}$&h!zo%_O2S;`O2!{j&S;a!}$E!#3k$S;b!#3n+c!x>6!|#%!t6&d!xH-!xx0G!sT0!&l[$8TO4S;e!#3?/;N!~s&O4S;f!y%%KQ!xb%J!xb&L!$P^8!#8$$;8O3Q;6!$_|/Y0S;gQ;I!%5l0!#HV$Q!%5q%!$mP'3S;hO2S;i!#As5!#>y%;_!sV,S;jO1S;kO2S;l!#Az+m!#AI5!#@d%IO2Q!&MF$!sk-n!#?q&oQ;m!$6}%!sE-pQ!$F}%!u'&;nO3S;qdS;rQ;q!$Fw&!sC&!#AP7!tK%!y6+h!y6&!#5#%sO2S;t!$I]%1O2!ue1s!v=-1S;uO2S;v!#Bo0!v2$!#CS8!sb-O2S;wQ!sb/S!y4$lO!&cZ&!zc$2VQ;_Q2WQ;_Q93Q95!#`}2!#`]$Q:h!#`s/o!#orQ!#`4%!#``&e!#``:SO!#oe:o!#oe-o!#cA1q!s[7:9Q!#uP&t!#N/'s!#h2$qftfufsfrf`fafcfffhfl!#uPjO6Q;nf0O!&VA$K!#@v&o!xX1H!wt3xO3eQ!|K%!s@+g02Z9S;y!s;0O6!}:&;I!%5S+;hO3S;zO3S;{g02[ES;|!}>$J!sA$!#BM+{Q;x!#BM5!#BRU!%Ss/!#BO?p+01L!#BM7!#701!#6Y-!#JZ'gO2S;}O1S;~O2S<0O2!#>R$<1O4Q;^Q!#6`&!#4sC!$w$E!$J|7>Q8CO1S<2O1O1S<3!#>#/<4!#>:3<5!#>:%<5O2O3S<6Q3Z!#>:+1NQ1oO1S<7!#>#+!sl$!$gf8!tE$!sm$8Q;hO4S<9!#>E;!s+/!$gM'!~R$!#;F-Q;OQ!v[=!#>S2!s%/>Q3P!uY%:O1S<;O1S<<!up+2S<=!w?8!#>p1<6O2S<>!#>p1;ZO2Q<>!#>p2<6!#>p@!v+$O4O2S<?!#>p-!s^$<?!#>pWeQ4U!vP&_Q9`!#<S-!#<M0!zc,hO2O1S<@O2S<A!#<`&<B!#?:-JO2S<C!sn'!#=w6;t!#C7'S<D!#>vD!&KN%<E!#@h'<FQ;OQ;R!xK%!sV/;K!#>V/kO2O2S<GQ8sO4!#@m/;d!#@I%O4S<H!y+%LQ!xH%K!xH&M!#>V;;`Q;zO3Q;l!#>V/\PS<IQ<0!zK$S<JQ1!#X{4]WS<KQ<@Q;uO2S<LO2S<M!#XF/CQ;~!#;B2<K!#Wl+v!#Mu%!s]+!#;y'k!s]5Q<@f0!sU4S!sI0;~Q;!vH&N!#<#+!u9$OQ2VQ;kg02^5S<PQ;j!#7B%!sK%<0O2S<Q!sK$~Q<PQ;}!sF&!tT3QQ<O!tU%NO3S<ReQ<R!$xL&<J!s<$!$xL%_<S<S!vc&3S<Tg02_hS<U!vv'!t'+<TQ<N!#835Lp!#88S!%e&1!#85=!y-$OQS<V!|mE!{U&v!#4G'!|u%S<WQ;FQ!|E$<CQ!{i'!zDD!#O@Q!#8<1!s2%pO1S<X!#7h&Y!#7{4Z!s95[!#86&[!#7G$\Q8jQ<S!#OJ5!sd$!#8-+!sA0Y!sA0!#8d'<7!s{%]O4S<^!#8A;!vQ%!~B&!#4K&<M!#41%!vg;!#832>Q!#7n+S<_O2S<`!w18!#7q2\O2S<a!#7q1<=O2Q<a!#7q3\!#7qA^!#7q'b!#7q/\O1Q<b!#7qWj!#7U6Lfi!#Hc%j!~;%c!#Bk0!zU';MQ9cO4S<d!#6L+;KQ4UQ8!#P>1KO2S<!&hi&!#7'$!sU&!#@c0<!$UN$!#P}$S<f!#82C7!&JS%<g!#:&-;e!xG%!sS/;b!#8//l!uP%h!#P^$<i!#9e/;Q!#9]%O4S<j!y'%MQ!xa%L!xa&N!#828<SQ<AQ;vO3Q<M!$yB-!#M%+!$UD-Mp!#3~S!%r#3!#3{;!tu$!$US:!w{29A!w{'<eQ!w?'!urG!$j?0!#547!}:8!|q,!#Ph$<kO2S<l!}M:S<m!tO%!}-:!$jGN2!sD7!s>+\O1S<n!#4u-o!#502!s$3S<p!#5@&p!#4C$q!$j2$a1S<r!#5&6oO!#]i:!tI$!&_~62Q9!&_{'S<s!$j7%<s!t?%tO4S<u!#5\%!vJ'!&Zk%f!|h$kQ4gO3S<v!$j2;!#F-$!%qr'S<xO2S<y!$j21<zp!#5OFqO2S<{!#5O2`O2Q<{!#5O3q!#5OAu!#5O'|!#5O/qO1Q<|!$j2A!{U8<l!{U?!$ii$!~H=D!vy4vO3S<}!$i^%<`!$iw+<t!$iw,<`!$iw6<zQ4yQ<vQ<_Q4mQ<x!$iw%<t!$iw+<x!$iw%<vQ!$iw-<vf0O3S<~!s3$~!#3b/Pp+01O!u8$p!#3qI!%~i9!#3h5p+01Q!$b7F!$gi1!#9Y'l!#9Y%mO2O2S=0!#9Y9FQ;G!#9@-LO2S=!&]o&<gQ<lQ9`!#9c0NO2S=2!t_7aQ8S!#8~$=3Q;DQ;EO4S=!#8y,!#8s0Q=!#G#$9BO!$iUF8!&ym%=5Q;OQ;P!ys%!tx&!#c'0!'Nj$9e!u/1MO2S=6!t'97!&#a%=7!so0o!so%c!#L?-;KQ<h!{E&O!$d3%PQ!$iR,!~23!y>$!{S&Q!$iR0X2B2pB112X!$iR'<v!$B^$=8!$i12!z&Qp+01E!z,Kfh!u<$!z/G!%$T1!z/+k!z/&!#>8$=9!z/:!x$6<l!wq'!wd2=7!#A:&!wD0!yY09!t&$!wT'!yY3!z;%<iO4Q=!&f,0<g!xW0n!xW%!#Ss2<G!#;w%!xW'O!$id%N!x>&P!$id/!#f=3!#NL%kO2S=:O3S=;dS=<Q=!&D1&=!&D1-=f0Q5:O2S==!$V&-1!st'f0O6S=>!sU+!t4+!s[%?!yN&@!&E;<=!sq-2S=A!t52I!t0%B!t051IO2S=!&`&$S=DQ5{Q5|!#fq+Q!&X-%=E!uv21IO3S=FQ2X!#dT%!#dq%q!#dq1s!$X0Ew!$X0-w!$I-1y!$X,Z[O2S=!$X,/=!$X,;]O2S=H!#gI9y!uV/y!uV2{!$X0:!$'GA!$F_V86Q!&P;-!$=#B2O6!$<iAUp-0Q=Ff1!u4+12Uf0Q:}f;O!%7z%S=I!#i/^!s+$X!#i$$!s2;!#>[%X!#5~+4GO3S=JQ!|`;==!$7d-!|V2K!sK'?!sn&L!|F<=A!sn2!|7&M!sF'!&ND$S=NQ5VQ5WQ=EQ5OQ=FO1S=!&#X&!&KD'tO2S=P!#tQ0]!#tL&]O2O3S=QO2S=RO2S=!#[X$!&'?9W!&K:&!&@q:!#59$6;Q=PO1S=TO2S=U!#tk'=V!#tk/1LftQ=RO2O2Q!sA%!&&_/!&J1&sO2S=WO1S=XO!&&i/6DQ!t'+!&Ia,!sR%Y!u>,4U!sN,!&&N0=YO2S=ZO!&Ia;Q6G!sv$!&I\$Q6H!s4%6!v1,V!uC/!}h%!~A$\!vG&K!sN+=[!&&U%=X!&&U,=]Q29Q=XQ2CQ=\fhQ!&&U3=XO2S=^!#GP$!&&U,!s`$O2Q=^O3eQ!&IC,Q6QQ!vJ$!&&J1=[!&&J,=_O1Q=\Q6!tg$=_!&&J%=[!s5&!#E~$=[!&&J'=_!sg$!&&J&tQ1LQ1]!&&J/=_Q6X!u}$!&&JJ=PO2!xq&S=`Q6[!y$'6!zB<VQ=`!zCA=Z!&&M:!sf&S!sfG!#IY$=P!#s{+=QO3S=aO3S=bQ6^Q=PQ2J!s<$O!&&P/!t4&b!&<2$O5S=c!tb0!s5$!&Hc1!sZ$p+01Up+01Tp+01Sp+01Rp+01Qp!#Iu>!%,3B!#Bk7p+01W!$7yC!$7<1!#BZ'r!#BZ%s!x#%d!#BZ8=2Q=3O4S=e!#G:+RO2S=!&HR39!#lI%=gQ<lQ;b!#Gn0TO2S=h!ts7aQ;M!s`&iQ=1Q<g!s^/PO2S=j!t:4?!sX&k!#C_0!%,V$;GO4O4S=l!#J=C;D!sn&mQ=6Q=7O4S=n!tK,QO2S=o!tK4^!s[&!&#X%Q=WO2S=qQ;K!uj1SO2S=r!tH99_!sk&!%5z0uO2S=tO2Q<EO4S=u!ss,OO2S=v!sg&=!'32/frO2S=wO2Q;P!#EL$S=x!#EQ$VQ<yp+01U!#EQ%W!#Z;D!#Y{:!s82>Q!#Z0+S=yO!#Yv2=z!s95{!#Z1%={!#:P$|Q6{Q!&J2-!#Z/-!sg$!sM$}!sD'!&0q,!t@$2O3Q=QO5S=~!#h;;=eQ!zj+=gQ=U!zY'=hQ!y8'!vL,!#51%!#h3-!&Lg+2S>0!vk8O7S>1!#Yb/=|O2S>2!#Yb2yO2Q>2!#Yb2=|!#Yb@!uT$O4O2S>3!#Yb-!s^$>3O!&0w6W!#5R&tQ=a!&J%'=TQ!&0w@=}!&0wC!$%&8Lfs!#3V%tO2O2S>4!#3V9vQ=5O4S>5Q!|%+=sQ<l!{X$!|L/UO2S>!#OB&=nQ!}?+!}-+!tO%>4!~S%!}3$S>7!~SEO!}1%>8!#54'>9!y;0!~5&PO2!yC&S>:Q!#4l1=i!}90v!tS$<gO4S>;Q!#4`'=kQ=q!#4?%O4S><!&23&!wf'<yQ4xO3!z<%!&26&X!&263>!z<$=!&26$>=!&Jn,=PQ!&Jn,!t%$p!#9~W!%@3G!#9~5p!u#$QS>>!}79!xX24U!xX'>6Q!wt'><!}7%WQ!|p%V!|p&X!#iK3!$Ud&2FQ=wQ;iO2S>?!wM$!$<9/2Qf!$9N-2S>@!#},0frQ!#|M12Q!&4=1>AQ!s\+!#|U02Qfr!sQ1B!#|Y'=wO2S>CQ2VfrQ2WfrQ2Xfr!$qM$>D!#OQ%r!#OQ1t!$qJ6>E!#R+2x!$t7$>F!sm&x!#R/1z!$t76>G!#R2G\O2S>H!#R2->H!#R2:^O2S>!'wO%>J!#R54z!#R5-z!ub2|!$:X7!$W}%1Kf~!$:N$|f~!z@$f}fkflfnfqfw!$X/m!xh1Q>!$AG,O2Q>BO!'h]4>C!$B8%!z4%K!sP4>?!s5&!'QS$=wQ;zO3S>LQ3IQ=w!$:73>LQ>B!$%&/>>!|O<=u!|A,S>M!|DH!$8LB!$#94>Q2!$8'1S>N!#=_3>O!#=_%>OO2O3S>PQ!'eK-!%[V-!sd$!%[q82!w4%3!$81$>Q!#=Y/!uX%!s2&!#6{,!#6[1!#7%$>@!#C|'!#_Z&W!#=a3!#=g':!u:%RO!#=n,S!#3|9!#=k/>PO2S>T!#=k1>0O2Q>T!#=k2>P!#=k@!uf$!#=k$U!#=k-!s^$>U!#~xV!$7O8Lft!#=0%!$}2$>V!#=09jQ=k!#AN$>;!#<w-VO2S>W!wF'!#;p6!#<w%!'Dy$!#;x&XO4S>Y!#<zBF!#<z%Z!#>X+[!{U'S>\Q>!#f\1!'\10w!t@$=!{y$]!#>`/4U!#>P%!y#'XQ>!#C;&!s-$Y!#~j83EQ=W!$7v$>@!$7v+Q5}Q4v!$OI3!+<h'>^!#Z'%>^!{x%_O2S>`O!$OL5>^O2S>a!#YG'>b!t1&!$j0-5}f0Q!sf$!sP,!#Yn1Q1I!sH$O2Q>b!#:=%>aO2!sG,5:!sG&S>cQ6[!sW+!#4-'c!t+$!#4m&5}Q4g!tC,eQ4vQ!$cd%Q8bQ4v!#SL+>_O3O3S>dg02acS>!sR$2J!s>%6S>f!t0'dQ>a!#58$S>g!#S//Xp!#@9W!%`WJ!#@95p+01Y!#S5'!zY/!y~/!y^2!{G/2Qft!|J,S>hO!#EO+O4S>i!z$BQ!$H[P2Q!'b&+O1S>jO1S>k!#734l!#73&!',\$>mQ3Z!&1%+!$HA-!sd$!$$r84[O1S>n!sh%oQ>_O4S>p!$HDG!#3}'>aO2S>q!#3U8>WQ>X!#Ct%!vG+!#7J2>Q!#7=0r!vf8!#7=2mO2S>s!#7=2SO2Q>s!#7=3m!#7=Ap!#7='t!#7=/mO1Q>t!#7=WK!$H&'=oQ=p!#=^%]!#6b-WO2S>!&x4&!#5X$!zA&!#v801Lfu!#7t%v!~8%!#K?%EO!#{UF;!#Wa%>w!wf'S>x!wi/!sV/>8!#6j/x!#6j$3O4S>y!#8S;2Qfu!|2/z!#8b,!#71&YQ!xG%X!xG&Z!#715>dQ>a!$6j-WftQ8xO2!#I,&C!#jp$!#Hm%S>{g02bmS>|!#Gs%!'Lc+1O!#sY$>}O1S>~!s<%fu!&#h$Q1Og02cNS?0fu!#Ep%Q1W!s2+O!'9|'2ckS?1!s?&Q2\!$sd,Wfv!#G3$?!sd$HQ?!$Zr0g02dRS?3!sM&Q1H!tc&2S?!+Op$!s7%Wfw!sn&!%+T%?5!'S^$!sn,e9S?6!sM&Q>}!uY&?0fx!t%&I!u$-e_S?7!s@'!sS+!#uP$OO2fy!sR'Q?0!#t:'C!#Jh%!s3&>|Q!#tm%Q!vZ'Q>I!v[+Q?0Q!#J%%O2Q>J!vP,Q?1!s@'!vL2!#Jg+_O2S?8!uj&9!vZ&9!vZ0Q?3Q!sI&Q!vK1!sm,`O2S?:!sm&;!vY&;!vY0Q?6Q!sI&!vU/!sj,aO2S?<!vc3Q?7Q!s<'!v_-!s],bO2S?=!tm&!'@g+?0Q!s<'!sW2cO2!vz-p+01B!v|1p+01C!v~/!s7&!zY'!s5/!w2-!s=,!w42p+01D!v:&>O2S??!w+$>!w+3!sN,!w-2p+01E!sg&@!v{&@!v{3!sK,!v}/p+01F!vr6!s>-!vt-p+01!#|D$!s0$!vk-!s@,!sP,H!ve2M!&`K%!~U+!'X:%?AO1S?B!v{,N!v{'X!t$&N!#S=%!t#&!s5'!v{2!s=%!&9\%1XO2S?C!w-3O!s?&D!{1&D!#T?/!w'&O!so,X!~c&E!w6'X!so&P!so&F!w6&F!w67!sK%Q?A!w60Q!t,&!w63Q!sT2!t7%R!s<$!s0$!w62!s@%!sP,S!s6+!#W</!#VY8!%;G&!&boS!$$KV!%f>%}!$$K2!%,`938!$$e:3O6S?GO7!'TGD!'Rk-!tiB5s!%EL,!%WNHUS?H!v`&!~&%5i!%7{+!#:^%!$/N$!#;Q+!zm+!s++!%<]&US?If0Q1HfL!}|&JfLfQ!|R$O4!#YH,!$&<4P!s+$Qi2Y!&;6%!sU%Yi2Z2r!$'L$Zi2[2q!s2%[i2\3H!+Cm%\i2]3H!+D3%]i2^3H!+DQ%^i2_3H!+Do%_i2`3H!+E5%`i2a2r!'RO$ai2b2q!s2%bi2c3H!+Ek%ci2d3H!+F1%di2e3H1!sM%ei2f3H1!%1Z$fi2g2H!#[l$gi2h2r!s>%hi2i2q!s2%ii2j2H!t~%ji2k2H!t}%ki2l2H!t|%li2m2H!t{%mi2n2H!tz%ni2o1r!s1$oi2p1q!s1$pi2q2H!tw%qi2r2H!tv%ri2s2H!tu%si2t2H!tP%!+Iy$KQ2Qftg02fE!#As'1S?KO2g02fcS?L!#K@+!$1vD!%6$D8!%H/'!%5Q:8|!%5A&S?M!#]J'CQ1IQ>h!&@\+IQ!$R[1Zp+01Yp!#OGR!%4_L!#OG9p+01[!$?1F;bQ!#Ki'fQ=g!#Ka%y!#H\-XO2S?N!#G,&x!#\l+!#lc0Q1Lfv!#H\%wO2!s$%Q<!&/_H<C!#HY$?O!#J43!#J#'!tO&Z!#HV/y!t4$=5O4!#JD/9A!#I{'!#H4$Z!#H4%Y!#H4%[!$U74g02gFg00K=S?PfvO1!x3&!x-UOp!x-bf!tz$ZO!sy$Zp!y`]!tX$!%;KQ!tb7vfsQ!'45$!v9%O2Q2X!#It%S?Q!#iS%u!#iS-?5!#kA1?R!#l02{!#=n%S!sf&{!#l01}!#>o/!sm'T!#l0>!#Gf'U!tU'8!#k~1!#F?%!s|3VQ2Xf}!sc&W!t_&}!sb1!v>$!sd8X!#=y[!#=,987Q?G!#=TD!&yTI!%[-+!#<`%!+Z}$3>Q3?O4S?Y!#5J4!#<o0Z!uV'cQ8:!%MW$!%S$/!s8$Kf!s/$!v:-!#<c,[f0Q!$MB$BQ1m!#BC$BftO!#8k$!'qZ`?QQ!ys2?SQ!y>>?UQ?VQ?WQ!w~u?GQ88!w~-8!#@r%!w%C!v~+f1Q8!#Ns$f1!vG%!vk4!vh$!wA'!vf$!vmpfk!%Fd%\fpg02h[S?\Q1^Q4!'mm%O2S?]Q4N!s4%fuQ>vO4Q1bQ?]O1S?^!#}V$ZO2g02idS?!$8O&ZO2f[g02jmS?`!s7$fufvfwfsf]O6Q1=Q1!,+l-FQ1Gf4O2S?ag02lJS?bQ1^Q!tI/{Q1Lf{!#9j%|O2O2O4Q!tO'`f5O3g02mNS?c!tQ&af6O3!+w'%7!~L$Q2:f~Q1Cg02nRS?dp+01Af|f0O1!#Yt%0O7g02ocQ1G!tN3~Q1Lf~!tN%!~z$O2O2S?e!tT&S?fp+01cf8Q!$:6$BQ1xO2S?g!$A,%!,#b'}O!,#b0?hfpf2g00FJS?i!%]['Q?gQ6TQ7MO1O2f~!#L|%eQ?gO2S?jO2S?kQ2^Q2Xf~!#Ov%KQ1I!sP$!#4u1A!#4u5!#7E1p!#Q{$!$OX'!s6$!#7H0p!#Q@$!$O^XhO2S?!+oE/?l!#|R:jO!%7~9p!#Rj,!ts'G!ue5I!sd71!%bl'!&a_=mO4S?!%oVC!%kw]!%go&!%muF5nQ:tO3S?n!#7}1S?!'}:+!%oj]!%op01xO2O3S?pQ5pO3!t{N!tm%?p!#9l2!%h$G!w],!%f:'0!%fk$!#9[$Q:;!%'=$S?q!|$,!&$/$!|l$r!zO$f2!y%&Lf2Q:OO2S?sQ?r!#:=7!'zX'p!$`^/Mfs!#Ox/!#6NYg00G^S?t!,4U$!}X$O2eQ1c!~62g0314S?uQ?h!#L_$v!~C&?jO2!s[%g032=S?wQ?fQ?gQ?vO3eO9!,3l%8!s9$hO4g033IS?x!#4]1p!#@L$L!s-&!#4c&A!#661df9!$,C$Bf|fdf3!|s&!#A-$S?y!|v,@!|v5B!#AT7z!#3`5F!#D&%{!sv,F!#3c4H!#D07|!#3fGiO2S?!#CX&~!#3i&}!#3i:kO2S@0!u67@1!u&&!#_K$S@!#3r,HO2S@3!u}3J!sm84Q5gQ5j!y}%JfxO!+3ff?yQ!v~2?{Q!v@>?~Q@1Q@2Q@4!#5T9!&ox-!%vy9}!#[6H!&Ht$!%b:+8S@5!~gG!tg'KQ9!&AB$S@6!~X%!,%g2!&oG&@7!vt%M!vy%v!#E,g1!,6U-p!&YT$O2Q!#=#-!|\%AQ9:O2S@!#KB$!{n$!#4'&!{{&!|{'!sh$S@9Q@8!sr$2^!yq&!|G%S@:!yq,B!zh%??!y\1;!|[6!|5%S@<Q@3!|Q3J!|Q7@=!|Q?!{m&S@>!sp&@0!|D;m!#=/7S@?!th&!{p%S@@!uN,JO2S@A!|A3L!sm8B!%y26!&?14!&?$18Q7MO1S@CO2S@DO3!sM'!&0<$KO2S@E!sR,!$[E%@FO3!&0B%S@G!t1E@CO1S@!'@f$@I!sM&@EQ!&T9$!sn&J!sn&!s/,G!s/4!sJ8!&1#M9wf2!&1#6x!&U$'6O2S@!$IH$@L!#LGY5o!~JA5nQ35!&'s+O7S@M!&,'v!&2[':rO3S@N!#A?/!#@sG!&0q,9zO3O3S@O!&,R1S@P!u2w!t|%!&'V+!t|F:6Q:oO3S@Q!tq4R!tqxQ!vo0S@S!sVBO!uI0S@T!&Fof:!&/u}!&3V+!&/uF!&2b,!zl]98Q2}O3S@U!xnN!wP%!&X7'!#p=$S@VO!&WfW!s+$!&0~%i2u4__x!sL%u!#V~0!s%2!'U>'f5!#:X$W!#Hd+5!&;1$@X!#Hg&!&I[,!s?$Y!&0o$O!&0T/!sZ%Zf4!sZ+4Q:z!&0M'!t+-@YO2S@[f3O2S@!'4R$Lf3!t/&8O2!t+%S@]O2Q5wQ!&X7%d!,UT$HQ1If;!sw-Q1Lf8!sc&9!uB%^Q1O!&X~&!t'$:!sF&;!tY$@^!#:-4_!s5/!s+>!&1SBu!#Zh,p!#{L$j!#>x$Op!#f:&!$VK$f<p+01Lf;!#X{%zf}p!#f4&GO?!#@ue?tO4Q?w!#JL5BQ@9!#J8%Q!#@k$3ei2v2Hi!yK$v!#Xn%;!#YH%9f~!#YH$!sb$f|O7!$vw1p!&vj%@`!$D&0x!$vz&!#Q#$@aO2S@bO2S@cQ1!$vz8f;f0!'rD@!#m<,p!#LU$S@dO2S@e!#l_%1S@f!$D41!to$Q@!&wZ$!sD%!'z`1!sv+@O2S@gO1S@hO!$w&/7SQ!t1+!$w&&@g!u>,4U!sF,!$vz0@gO2S@iO!'zJ2Q7UQ@!'JA$4Q7V!s2%!'z@&!u331xO2S@jO2S@k!'zC-:Q@j!#\e%@h!#\Y,@lQ29Q@hQ7MQ@kf1!$vl4@hO2S@mO!$vl2!s`$O2Q@mO3eQ!'z81!v4$!$vl1@j!$vl,@nO1Q@kQ6VQ@jQ@n!$vl%@j!s5&!$vl$@j!$vl'@n!sg$!$vl%!uc&LQ1x!$vo/@nQ6X!v$'!$vrJ@`O2S@o!xg&S@pQ6[!xy-!$vx8f:Q@p!zAA@i!$vu:f:Q@c!scG!$c^$@`!$JL+@aO3S@qO3S@rQ6^Q@`Q2J!s<$!$vr0f:Q@r!'rq$O5S@s!t\0!s5$!$vo5ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01!vG$!$d?E!%\%Up!#tB,p+01fOQQ3!ss$!tkL!}f,EO2S@tQ@`f:f9Q4gQ>af8f7p!u4hO!sU$e!$HP3!s%14iO1S@uO1S@vO1S@wO1S@!+=M+2S@yp+01dQ3Sf;!$saM!$sU1!$Ly1>Q;T!$LM'@!$sN4@{!s95|!$Ls%@|!#77$}Q6{Q!'}\/!%mv,!sg$!sM$!+>e6@!$t#%Q@aO5SA0!$LsG=m!$#}'!$#m']O2SA!%>@'aQ=!,<J%A2!sL/aO2SA3!$#E2=!&2A%A!sP&!~P%A5Q?OO!$p5/cO2SA!%E79!sK$f7!$[$&!sZ+[O2SA7!t;-!'1;%A8!sL/_O2SA9!tg4!,Ce%A:Q@eQ>Z!$%cG!tW%8!tW4\O2SA!,>?,=!,?;%A<O4SA=!sO,!us$>!tZ4!,D6%A?!t0&:O2SA@Q>!,8Z$AA!sg,bO2SAB!tl9=!%I[%A!&:H%Q@tO2SA!&:F'aQ<!+HD%AEO4SAF!s},^O2SAG!sw4v!sU&H!sw&4gO2SAIQ>8!$'h-!}45>Q!|l0AJ!|l5O7SAK!$R^/@}O2SALO!$R^0@yO2QAL!$R^2@}!$R^@A!+Dg'A!+VN%!$R^$!s^$AM!$yb3f;!#8?&tQ@q!+'X'@dQ!$y_@@!+DHD>8!|a+AGQAHO4QABQAFO4SAN!wI,dO2SAOQAA!zDJ9!zD'A1QA2O4SAPQ!}6+!|}'f;O2SAQ!||'!|o;=!++,%A!'mm%!#7c+FO2SASO2QA8O4SATQ!|X+A:QAI!|G&SAUO4SAV!$xd&f!vk'!$xd+eQ3SO5f<!$xa3AKO2SAW!$xa$AW!$xa,7zQ@`Q7!y,$X!td$!$b_/8!':W%!$TT+AYO2SAZO!$ux/p!#?y$!$u{&83Q!sH+!+&{2!sQ&!$ug,A[O2Q@oQ2V!sB%2W!s-%@:Q!#aE1@<Q!#`i=@>Q@?Q@@Q@!#cc$!$-'m!$,\F!#s[$j!+$2'O7SA\!$-`+!+$/J!+#x'!%kB$A]Q!+#c2p!#=W&CO!+#i{@o!wi/QA[O!+#i4@o!+#i&!sE/AX!s5&!'se$@`Q8?O3SA^Q8A!z%$!+#Q-A^QA[!%w05fp!#C4W!%;MO!#C4Zp+01g!%;P1ANQA!%o9&A=Q!#9t'!#9c&!~J,BO2SA_O2!#9n%O4SA`Q3SQAV!#86$fQ!#7o$eQ3Sf<!$wCM!#A]1!s8$9JO1SAa!#A61Ab!#AI3Ac!#AI%AcO2O3SAdQ!+$S-!+$8-!sd$!%wQ89J!#Aa%Ae!+$S$Af!#AF/!u`%!vV0!#6M5QAZO2!#6K,AU!#;J&f!#EX6>Q@wO1SAg!#;R-h!va5!$g/1AdO2SAi!#;O1AJO2QAi!#;O2Ad!#;OAf!#;O'j!#;O-!s^$Aj!$g/V>Z!#:o+9QA:!v&&T!#AH-eO2SAk!vi?!z5+CO2SAl!vv+O4SAm!#;HAA@!#<>/SAnQ!#AK'ACQ4UQA!%0j$A!&Q09>!#C#&o!t\3GO2SApO2SAqQ!#CE$r!|B0AI!#Bu's!xk'gQ!xD%fQ3Sf=!$w788>Q@t!+$]$AZ!$w7,8YQAZQA_O2SAtQ1!+$X7p!#}L$!#;-+up!#u$'A!&Cn&1SAw!$vY2AY!#Sn%!t-%x!sX%yQ!sP7!~`&O2SAz!sG$S!uh$zO2QAyQ8`!sF$QA!+$?%!#Tu0!{}$!t,'{Q6[QAY!s6%!#6L'{QAz!#70,t!s5&!$w:$!ux%3SA|Q8d!v-'!sb,|QAz!#705gp!#75W!%K\T!#75Yh!#70'!{75!zp2!zC-QAuO2SA}O2!{'-!z&C!#7'<>!#7'6!s%2!s>+QO1SA~!#6y'B0!#743B1!s952!#7G%B2O2O3SB3Q!+%b-!#7G-!sd$!#7G+!sA00!sA0!#RE+R!s{%4O4SB5!#7Z0!vtIAv!vi<!#K~4!#7R+SB6O2SB7!w35!#7U1B3O2SB8!#7U2hO2QB8!#7U2B3!#7U@!uY$O4O2SB9!#7U-!s^$B9!#7UWw!#7U+>QA?!u}&r!#7U-fO2SB!vd:A5!v\&O4SB;!#7@BQ!#6W$B<!#8j&SB=!#K>+ARQ4UQA8!wS%k!sj9>W!sj&>!#7C2HO2SB?O2SB@!#Lb$BA!#9P/AI!#9;%SBB!xT'hQ!x2%gQ3Sf>!#7C9bQA}QAlO3QAv!+%\/!~D$Q8xO2SBCQ!$[k1!}?$!#44T!%XjY!#44TiOQSBD!y8,!x+5!wb2!#45-1L!#IE$DO!$[V$!w{,!vzF!#Mv'!#g8&!$Cm/D!$9u4F!$Cm6!$0=4!$/y$Q@A!$0:2L!$FJB8{Q8}Q8~Q!+%7=oO2SBE!t{-QBE!$0M921O2SB!u+9!tx$N!$0M$BG!um,NO2SBH!up3P!$0M6BIQ99Q9<!wI%!y8$P!#Mhf!s+$!$j+%Q!$d8%!ys$C!$5@+F!x]$1LQB!$wj$O2!'~4,!x=&!sR'!&s;$BJ!|$3ip!|,X!$^[O!|,_j!$e9F?O!#67+3QA!{d'A!#67-gO2SBK!|\9AD!|C&O4SBL!#ZsG<!#Zs%SBM!#7S&SB!#O#-oQ9AQA<!}A$B!sq:>!&t6%BO!#6>2I!~$%!#\q%!sy&CQAI!#80%SBP!~9'i!~9&hQ3Sf?!~96!#Bh$B!#b<&!#3bOBJO2SBQ!#3\5SB!xY$!#3_8!#kX<!#@hC!#Q94>Q1!-1W%SBS!#@]-T!#@p2!s$3SBU!#A$&U!#@'$VQ4aQ!'~a'!#@e/T!#@e9NQ!tD$!&;U+>nQ!&;>$!%9t%BWO4SBX!#A$%!v5'!'z-%S!vd$QQ@`O3SBY!&;>9!#Q9$vO1SBZO1SB[!u8,\O2SB]!&;F1B^!w:5!#@{2VO2SB_!#@{1B7O2QB_!#@{3V!#@{AX!#@{'`!#@{/VO1QB`O!&;C:!|[5!|22!#:f0!~^$!#4b+H!#:o$SBaO2!|Y-!{a-!#6t$!{`4!&;g0BY!#ck%B7!&;Y+BW!&;Y,B7!&;Y6B^Q4yQBYQB6Q4mQB\!&;Y%BW!&;Y+B\!&;Y%BYQ!'~R4BaQ@t!'~R@p!$YS$!ui'J!ug%bO2SBcQAp!'~X5lp+01kp+01jp!#7gM!$oD^!#7gOm!#7XFA<!#7X+OQAo!#7P-hO2SB!'|O1a!sE,Y!#6x'e!#642KO2SBfO2!#75%!%qN/jO2SB!%r-9!#7y$>O2SBi!t&&jQABQACO4SBk!#7f+BOQB@QAHO!#t2L?O2SB!'+M%BmQA6QARO4Q!#:%'!sU+?N!sK&n!{|6H!y9,K!y9%!&<c$A:O!#wC/iO2SBp!t^>p!$gL$!t9&q!v`3LO2SBrO2SBs!#<6'!uq&>QAIQA!'zt/lQ!&=g,!#4S2p+01kQ3Sf!+[=-3i2w2B!+A0$w!+$89!y`$!uf,I!#FU&SO3SBt!+$>7!{uUap!{u~!{u/Ep+01l!{zH!#t,,!y<3!y'1p!#30&!xn'!xa@f=O2SB!#?Q&v!#AY-!xI,q!xI+!#7X3!{f1!tU%Bc!#@,%O4Q!}b+Bg!#8&/AI!#7[%!yE'k!&>U%jQ3Sf!+fO,!+%81BcO2SBw!#rh%!'_\$!&ge&!#Pb$xO2SBy!+%30BbQ2V!s+$WQBb!$Yt%!#K^4!%;[%BH!#K^+?F!#KT=!#KH1!#Jg%!#K;&F!#K;:3O!$jk=P!#M|1P!#M|4R!sd6!']D=!$SK,!$T/$JO2Q!'lE5SBz!'\?8!$R9$!'\,%SB{!'\B-!,iS,SB|O4SB}!$]TN!$KgZ!#v,?!'{H/PO2SB~!#v0%SC0!$LGY:3Q:1O7SC1!sgZ9~Q:4O7SC!+#M+:!$Jhc!s+$!'Th%SC3!xs9@6Q3A!$H`%6O2SC!-wU2!s;$5!'zl&:Pf:O2Q!'yvmC6!$H6'U!''O&p+01T!%#o'Sp!#6V&!#6e+R!%pA%p!#OY&Gp!#6D&M!'zBkC7!#hn$!'m$$Bb!#j$&p!sD%8!'zB-B!,f&$!sS'!#8-$I!#:&+LO!'zH&C9!#4,/p+01H!$#c%H!$#c%H!~M&I!~M2I!~M5K!#YKHO!$xy1OO2SC:!#YX2Q!$x|Y2!v-$;!#57-C;!#57:4!#57>Q!uh2Q!uh5S!#578!{<0!#4[:mf2Q9w!$_n$!#4H&!'ide2zQ:o!$w'$!'yOm!#4=\vQ!'yV/!'y/cC<!#3@3!$xI%::O!'xz%3AQ:RQ!'x/UC=!~_+V!$So'!~M,!xb%p!$%1&Bp!#AP&Jp+01N!'xMkC>!~K0op!#hZ%C!&UN$Q:[Q!'vQ%!tK$!~8,M!se%!tl$Jf1O3SCAQ1HQ!s8&O!#dP&!%KX%CB!{D,L!{D5N!#aa6CC!~16!%Qk$SCD!sv,RO!$wJ3T!$mw6CE!~4H5O2SC!#@E$SC!#ck%QC!#@H;7O2SC!&Tm6SCI!u&&T!ss&J!u&,TO2SCK!u}3V!sm8L!'vx@Q:jQ!'vh1!+-%$!%x\$CM!sM&!s/]!$lgA!'v9a:u!$kl/!}v,!'l'g!s+$!'k{B4Q9:O2f4O2Q!'iD\Q:}!~/&Y!~/$SCN!s6&X!#=k'!~:,!y/$Yp+01Zf;p!~F'Ap!~K0Hp!#ME&Mp+01Q!'ilkw!s+$K!s2-w!#[K%w!~l&BtQ4!'i4+!#J|-By!&W^-0QBbQ!#>q,C8!s^0!#>^,C9!s^0!uV$Q!#4-,C!&Y%$Q;2Q;3QCA!v[&JQC@O!'h,%Q!'h$$B!'h$6!'9m'p!#?^%1O2SCO!$+r'CP!%|t5;4f0QBrO2Q!sP,!$+o/!s{%!'gt'BfO2SCQ!t+'RQ!s|&!'gtDBrO2!'LK%!t9+2!$Bf+K!sd,;;!sH0!'g`5p!#W|%!tR$SO2QCQ!#B%%K!#B%%KQCBQ!#6>1CDQ!#5X=CGQCIQCJQCLQC<QC=f0QCNp!zm'!zh%p!{%'!u&$!za,!z\&!&6{l5:Q!'eF,CRQCSO!'eF'!xm$!'eA$B!'eA&!&$V'!'T5$BfO3SCTQ!'e2$B!'e2-CTQCS!$0B42!zO$op+01np+01mp!#aqH!$\i6!#aqv21!&TvCA?!#X^'BdQBe!#]~-lO2SCU!#X=2A!$Um%CV!#X|2O!#92$WQAo!#^o0nO2SCX!#Y4>BO2SCY!tV&:QBOO4Q!#b#2aQA7!tI&ZQBsQA!,jf$4SC[!#a[GC!$OI&BKQBnO4SC\!tq,kO2SC]!t?4!'3;%C^!#ae5L!#@g+!up&_O2SC`O2QAR!tg%!#aF,mO2SCb!tn9AG!t5&c!vq3PO2O2QB>O4SCd!#\p+BqQAIQA4!#[?,20QB!yi$oQ3SfF!$4yM>!#rk0!#s@3!$4q,C!,^,4C!,7m4Cg!#ro%CgO2O3SCh!'f1/!&=D-C!,7:0!&,R-C!,^K%QB!vi$i!$4[/!xa/CaQ!vw+!vC2!vl%COO2!vK4!#s#2>Q!#ro+O2SCj!vj5!#r[1ChO2SCk!#r[2]O2QCk!#r[2Ch!#r[@!uV$O4O2SCl!#r[-!s^$Cl!$4XVA4!~9,pQBqO4QCbQCd!}P/oO2SCm!v['\Q!{i+!{X1p!#I3&!{@+!|N$o!}-HD!}-+!#3g$SCpQ!#3]'!#3L0!|h&M!|h,!{g$SCqO2SCrO2!#3a%SCsQ!#3W:A!-yF%Ct!u83Q!sr%uQBOO4SCv!#3h+CZQ4U!#3W'!y9%1Q!xr$20Q3SfG!$5@8!#9/%rO3QCO!$E],;gQC`Q!'ef>Cq!$EX,CwO1SCxO2SCy!#?b+z!#?;5!#>V$C`O2Q!'eV'C{QCzQ!'e+Yp!#M_$!w5'!vA&|O2SC}!'e29C|!u1,O1SC~O2SD0!#@,0!uV$!#@''wQ!sF/S!w8$yO!&R:&!xF$2VQCqQ2WQCqQBGQBI!#O,5!#N_$QCK!#Nx2V!#Z'QC!&QH/C!&QH:29!#Yv>V!#Yv1V!#QX4X!sd7C3Q!#`W,[!#`W-Z!#Ij'!#Aq+!#>`+!tD$Ep!#`P&!%NY$p!#>B&S!'eL~:QC{!xr1!'me,!zC$D1O!'eL$C`!s@,Q;y!s60!#BL'C!'X'$SD2Q;|QC`!&Q{3D2QD1!#BO51!#BTX!$x?;!#BTq22!#BO'!#5s-!#4\-!#3}1!#5S-!#Hy-MO2SD3O1SD4O2SD5O2!#@~+D6!#4P>!$\0B>!#>05!,]]$!#=Y,D7!#=l3D8!#=l%D8O2O3SD9!'ec/!&D@-!sd$2O3Q8K!&T5$D:!$v,G!$Wt'!~|$!#:X7CmQCn!#v>$!u},!#=b2!#=e$ZO1SD;!#=j,D<!#7v6!#=j/D9O2SD=!#=j1CjO2QD=!#=j2D9!#=j@!ul$O!x-$>!#=j-!s^$D>!#=jWC!&C|'BhQCZO4QCXQCv!#=j,20O2SD!+}$&!#<Z<!{%$!#=j$!#<B$D@!$&LIE!wc2SDA!#B`,!#FB&C}!#F8%O4SDBQ!#?L'!sy2A>!#=E$DC!tk3!&~:$DD!#H{$DE!#@':!|F0NO2O1SDFO2SDG!#@>'O4SD!'ZQ$22Q!xu%1Q3SfH!#=m;Cr!&T]$Cy!#=m,<IQD5!z[$SD!-3M&!#=p,<KQDFQ!#;V$JO2SDK!$pJ0QD4!#=%2!'eK,D0O!$&b$!s]+!#<:'x!s]5QDF!'eK%!sU/!'eK0D4QC!$\4$DL!#<\+!u4$MQ2VQCxQ<PQC!-@N$!'eF&D5O2SDNQ2VQD4Q<PQD!#7a&!tO3NQD!#DB$DLO3SDOeQDO!$]$&DI!s<$e!'X7%!vT%3SDPQ<U!vb'!#8;+PQDL!#8;52!#8@X!%1Y@!#8@l23OQSD!#SgC!{>'D0!|E+!}p2D?QD@O4SDRQ3SQ!zgA!#O6Q!#8J-!s;$!'ep'DS!#804!$C23SD!$Bz&D!$Bz$DV!'ep/!#O1-D!$Bz0!sA0!$Bz&<]O4SDW!#8[/!ul%!s2&!#3-,!~O8DK!~2-!vF'!#8M2>Q!#8E+SDXO2SDY!~Q7!#8H0VO2SDZ!#8H1D<O2QDZ!#8H3!$BiA!uY$!#8H$[!#8H/VO1QD[!#8HWR!#5J6L!zZ$!#I6+!#62%\!#B|0!z7'C]QC^!#<3$DE!#9%-1O2SD!w3'!#7t1CW!#7l%O4SD^!#8oGF!{P6!sv&!#NS/QD\!tk$B!$\T$D_Q!#:V'!s~2A3!#8t%`!#8t2S!sh%eO4SDa!#;2/4U!#:x%!y@'3Q!xv%2Q3SfI!#8I8<SQDGQD0O3QDK!'elC23!#4VX!%?1E!#4Vg24!$:r-!x+/!w2/!vV29A!vVK!$Qs0!#5a'!~0J<l!~$-SDb!#5K%Y!#5KK!#]F7!s55!s%%!#]P'SDc!#5=2!s$3SDd!#5M&d!#5M$eQ4aQ!'ex'!#52/cO!#]X8T!$QD,!'G<%~!'G<&DfO4SDg!#5^%!uq'!$Lx$!'eN;!uG'@!/]+$DhO1SDi!u&,jO2SDk!$Q;1Dl!#5PDeO2SDm!#5P2YO2QDm!#5P3e!#5PAg!#5P'n!#5P/eO1QDn!$Q;;!zZJ<l!zZ3f0!~1>!$Pl&!'eG'DY!$Pl+Df!$Pl,DY!$Pl6Dl!'eG%DXQ4mQDj!$Pl%Df!$Pl+Dj!'eG2!'e:626p+025!}J$!#3?N!%KJT!#3?X27!$F|F!$^B0!#9{/R!#9{+!-4x$Do!#9{9XQCt!#9s-!sS$!$GB1aQA!%#:%D!$Lm3!t,$QCZO4SD!$q,-2!z4$s!u37!#:7&H!tS+UQCVO4SDt!z%-`QDDQB!+HY%!#;/GI!sv+bQCcO4QD!#mY4B!u>&u!#;@0!$P%$BqO!#p8-23O2SDv!tA9A!'8p%Dw!v03!&{i$!#=q&!uD&CQ<lQBn!|;/6Q!$Oq,!#312!z^$Q3SfL!$Oq0x2B4pB112xf1Q!'fI3!{9Vkp!{9~!{9-!zK$26!{>H>!{><Q!{>,T!{>%x!{>:!xq3!x`1!sg+!xb'!xU;!yp%G!#C:5!xG+Cu!xG+!ze3!{72!z10x!#Aa'O4Q!}$+Dr!#B}/<l!#Bm%!yK'5!$Ow$24Q3SfK!$Ow/!']D$=>Q!'f$'=BQ!'e&&Q=EQ=F!#d[%!#d8$SD!&/\,X!#d^4Z!sL&z!$4<1D{!#g45^!$7;$D|!sy,^!$7;4`!$7;6D}!$7;GAO2SD!&>?$SE!&DZ$IQD~!#gT:CO2SE!,wW$SE!tA3E!&2^&`!sG&4!u,,`!v$5b!$7;6E5Q!'bzex!#fV$!s2;!#<$%xQ!'bl'=KQ!'b0'=MQ!'aQ-!'aI'!09;&p!&yl%E6!':-$E7Q!#Xu32Q!y$&!%IP,E8!#Xy0!sn$!#XD+>AQ!sH+!'A'2!sQ&!ss/9!#X<'E6O2SE:!$-h%W!$-h%WQDyQ!yk2D|Q!y,>E0QE3QE4QE5!$-h'!#kz$e!$B#'cp!$]]&fp!#53&!#pc$p!#4T&Yp+01]!'>o|E:!v#/QE9O!'>o4E:Q!'>d%!sE/E7!s5&!'3t$E6!#kg$E;Q3IQE6!#kg3E;QE9!#ZR5<p+02;p+02:p+02!|#$8p+027p!#A;=!$aMU!#9$X2=!$/8C!#z01!#8Z-X!#8Z+[!z$%<!#8Z8!#?l+aQAk!#=M$E!,k'-28O2SE!%\i3B!+b_%E!%J+3!t>$QD`O4O4SE@!so,:O2SEA!uD7!#9A&N!td+pQDqO4SEB!se,!|-$C!tV4K!tV&D!tV3XO2SEEO2QCt!#A^MO!tQ+vQDwO4SE!%^++27O2SE!%^+3B!'`G%EH!wU0E<!v#%C!#An09O2SEI!tQ9B!%YE%EJ!uC3\O2SEKO2SELQDuO4SEM!sy,5O2SEN!ss4:!ss&OQ<lQCc!u{%SEP!#;s$<QDkp+02;Q3SfR!#qIM!#R&-!#Qj&!+X6$!#QO/EQ!s95!${K$AQE!%=2$ES!'Fu/!${j-!sd$2O3Q!+Wh&ET!#qN5E@Q!yg+EBQ!y4+!x{+E8!xn2!ut,!wk%!#_q/!#QX'O2SEU!v;5!#QD1ESO2SEV!#QD2kO2QEV!#QD2ES!#QD@!uV$O4O2SEW!#QD-!s^$EW!#_nV!$6b0!~}0Y!~},!-Jw$EX!~}9ENQEOO4QEIQEMO4SEY!z5,;O2SEZ!w9'FQ!|$+EHQ4U!{_$SE[!}0LP!#4A,E=O4SE\Q!#3~'!#3m0QEX!#3k/]Q!#3^:C]!{k&!$2C3]!sh%qO4SE_!yQ0<l!yI+SE`!yF%=Q!y#%<Q3SfS!#_w83EQEE!#qB$E8f0O5Q>fQ!'C<02=p!#9pV!$t?Z!#9pS2>OQSEa!vd0EYQ!xT;!wY/!#@m$!-`4,SEb!#5W,SEcO4SEd!};$!vs@!#41B2Q>jO1SE!$=74E!-t>&E!-t>$Eg!'CP/!#^J-E!$<a&!'C2&Eh!#3f/!tw%!s2&!yu-!yA2>q!yA-iO4SEj!uO%!#3d2!#3g$hO1SEk!#3l-l!yk7!#3l0gO2SE!#^22EUO2QE!#^23E!-syA!u\$!#3l$!#^2/!s^$En!#3lWt!#3l;Z!#3l+]O2SEoO2SEp!#3o9CQEDO4QEAQE_!#;v-<O2SE!,zj&!~q>!z>%Z!z>/r!#3'/s!#46IQ!#5R1SEtQ!#=G'!#=00QEp!t1%u!t1%u!|8,!t%2C!$%A%!#431^!#6{$!#?Q&wQEGQ!#61$!|0%>Q!y8%=Q3SfT!#3}5!'Cm+!#3l$EaQ!zA'!yr7!$0@J!-fd&SE!/?J4E!/?J&E!/?J$Ez!'MF;E!/?5%!sA&!%e-'3!+^;$E{Q!&8]%IQ!&8]%I!s?%|O4SE}!$0XGCcQEL!#:K7QEZQEc!#>6%i!#3y&!#>64!}H1~!}HEzO2SF0!}H3lO2QF0!}H4!/?OA!u\$!}H$F1!}H0zO1QF1!}HZ!$0H&!|d3EqQ!{n1!zq/!z=%!s2&HQ>q!#7a%!zK-~!zK@!%Ro$EK!&4h+E|O3SF2O3SF3QEKQ6WQ1:QF3!wL'Lp+01\!'=[$F!u{$5!sM8!#S&&KO!/zA%2QF5Q>eQE!yV$E|O3!&7g%!ss%O6g034bSF!-&/$!}$&O1QF4!sK$g035?SF7!s3$O1O6O6!'M@,!#:g$8xO2Q>{!'AT%!/r?$!'E;/Z!'E;2!#[[$O2QDzO!'A42!sB%!'E15!-|c$SF8O2Q1HQF8!#YF/!'A%%!-}0%!'E-4\!sd&9!$B~$F9!'@v6!sK%!'E-2!-W6&!'@v2]!sT2!t7%!&G`$!s0$O!'@v0!s@%!sP,_!s6+>|!#\a+BO2!v`1QE1!v^/Q!#\~%O2QE!'Dj0!s@'!'Ls:2DO2SF!'L+%F;!ve&;!ve3Q!sI&!'Ls:2EO2SF!'+X$SF=!vn&=!'Ls3F!'L<2!'Ls,2FO2SF>!vw6Q!s<'!'Ls62GO2SF!0x8%F?!v~-Q!s<'!sW2HO!'Ls2h!v|1p+01i!z^3!-XJ&!wo&!s5'!zh2i!w47p+01!,x]$SF!,~}%F@!w%3!sK,!zh6!-5[$SFA!vx&A!zh7k!vz4p+01l!vo6!s>-!zh2!,kI$!s0$!zh2m!vj-p+01n!ta&B!ve+22!$N7$!'L],23Q!'L]023!#f#%!sl%!s5+!ve1!s=&Q!'LR324!#g4$FC!ve&C!#fv/!ve%!sK&Q!'LG325!sd&D!ve&D!ve6!sK&!'LG126!s<%!ve3!s>'!'LG027!s<$!s0$!ve1!s@&!sP,8!s6+!'LGEQ?HQ?If0Q!'Gk+j!'GkH!s+$!'/z$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!0h/$g!s+$!0fQ$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!0hY$!'F3$!'FD$s!s+$!'Eg+p+01YQ?KO2Q?!#S|&!$0j%!'DA2Eb!'DA<2?p+02>p!#PLQ!$kiK!#PLb2@!#tfFDCQE!&=l$QEGQEH!#B}%w!#Ia-=O2SFE!#?h&!#HD09A!#H4%!#I<IR!#Jw5!ss&!$iX6[!#Kq+!-lY%!#Us%!#Ak$!t78Cb!#IJ7_!#:c$=O4!#Kr/>q!#KP%!#B,&?!#B,%>Q3SfU!$3r4g035`Q?P!wB$!'E1&!xvU24p!xv~!xv-1X!uL$OQfTfT!tyZfQf!uf$!t}sZ!s0+XQ!'Ek&!s9$O!'En$p!#BB+!#uB'[!#uB4!/@RE!tU$!#5g%!sp'a!#x;4!/@bR!#@K&!sj%F:!#x$1F>!th8X!t9&!uN0c!uN5!/@^7?ZQ!'Ba,h!#sC'!wN$\O!&|]ep!#sx&!tf$!%Q_$f~fOQ!'>|$!&by1ZQEp!&by%fTO2Q?_Q1GfTO2g0375!'=E$2?!z9$1ZQEof}fMO7Q?`!s9&p!xq'!xv%fJO!'?$3?aQ!'>q3p!#{P$L!s-&!#3+&cO!'/j+fZf5O3Q?cQ1Gf[!'>o-p!#{g%!&dP%eQ1CQ!'>p$!{&$a!'>s0Q!'177c!tK&c!tK,fO2SFF!tN,]f8p!{t'!t2-!|;$c!t2/SFGfUf!{X'!-?I$SFH!y3,d!y35f!y36SF!$i+6!-?U$SF!%7/,j!{a5l!{a6SFK!$$vGMO2SF!%;:%FM!{t'L!$$v:!sM$!%;C7FO!u&&!#Dr$SFP!u&,lO2SFQ!sx,FB!sc3!&bp$!&Gr<!0?B$!'I7<SFS!'24'op!$&6$!|]eQFHQ!w^2FJQ!vx>FMQFOQFPQ!uG&!'27?!'1>$!'K[AISFTQ!'0h%!$5m,^O!'0kwfO2!'0k7f!'0k$FU!#J$'e!#5W%!sE$e!|W,hO2SFVO2SFWQF!$<\$!'0n'!{^%SFX!y0,f!|+5h!yt8Y!|+6!{^%SFZQFQ!{z3n!{z8[!#8`?!%~g%F!/'R&FN!{m;QO!'1$7F]!th&!#Lv&^!u`,n!u`42!';/7F_!'0}>!'/&S!sJ5!%ASA!'-[D!',jD!'&5D!'+J[@TQ@S!-5AE!%O?N!&~Nf!s+$!&~F?!&~5'@Xf3!|L'f3!--v$!&}y-@Z!'G^0?!&}o-@]Q@\O2QC4Q:RQ!&|:z22!$yD&!$Bs$!$1$+0f!$b7$!%D2$Zp!#F3&\p!#DR&bp!#Dz&k!&|I~+01eQFW!'U=&F`Q!#4L$3e!wK$!&|F2!#=e$!#>w-FGO7g038CSFaQ!'VV3!sJ%!#55&!#>Y,SFbp+02If^!sD&hQ2@O2SFcQ!&xh$2AQ2!se$aO!1Mu,SFdp+01GfXfW!#3'%e!#Du1e!#5b4!-H]6!#5_5k!#GE1k!#>b4m!#GEQ!#5A'NO2SF!,fx/F!,fx:2PO!%%&=m!ue2m!ue5!-HW6!|R-!#<91!'UhD!'T?,!%Yz:!%\;\!-EH1!xr$fO3SFg!s9&3^O2!'TaUFg!sS&!z]$9T!sW7O5!'T~PSFh!vf,?q!'RV/!-=F$!u5$i!u&$!#4+&?sQFi!#=X%!wZ-!#3Q1SF!#BU$!$Nw+!$&?$Z!'TefQ?wQFbQFcQ6TQ?uQF!/u\$3eO:Q!1Xc$^QFcQFdO4Q!}|%F`f_f:!}Q&i!uN&k!}Q3b!}Q1lf0f4f3QFXQ!#?O1FZQ!#>s=F\QF]QF^QF_QFhQ!v$'3!v$+4!v$q`QFk!v$'l!v$3:QFkQFlO4g03:8!#4}5g!v4&gQFVO2O4SFm!sL6f!#Cy'!#CZ'iO2SFn!sY%o!sY2!sT&j!w0$!s3+!#x[-!1],,Fp!#6E'O3O3SFqp+02Kf`f;g03;BSFr!t,&Fm!#6k%sQ!sK+Q1Cg03<MSFt!u-6h!#75'!ty%!uw@!uQ+jO2SFu!sV6!sQ&k!uN/kQ!u72f0O2SFvg00FeSF!-mc$!#bn$p!%IM%Fx!#UD%k!%YY$FyQ1cQ5O!#i9$!v{$!'=P$Hf1!zs+FuO2SFzO2O2O1!}3$Q!sn+l!sn&{Q!t>4lO2SF|!sN,mO2SF}!t>3k!#?c$Hf3!uL+!v++lO!#`7%!tE+!su'!-mC$SF~QFw!su0m!-a?,L!sP&!su'n!su,SG0!tW3l!s`3l!s`,o!s`/1!s`/!sR%20!~8%G2!sk220!wj%!u:,O2SG3Q1cQG0!uJ%!tX5mf6!sk%6!u:420O2SG4!sx+!tX5!#6:%G5!sk221!tX76!v^3n!-L2$Hf7!tJ&n!tJ,1!u|/7!tJ62!tJ&8!sk222!tJ3SG9!ul3o!tH3oQ!u_-!vI%!tC73!tC&!'%t$1H!'ph&23!tC5;!ue/!sM&4!sf&<f!+GE$f9!s?+!sf,SG=Q2^!u%221!sY31!vK,2!vK,!u3&=Q2^g03=SSG>!u5/!sY+!ud$SG?!se&SG@!vy/!sM+5O2SGAO2SGBp!$e=%GC!ti33!-Ph$Hf;QG?!tU0@Q!tM/7Q26!#H#$4O2SGD!v6/!t3%Ep!$LF%GF!t334!'G~%f<QGE!t30D!t308!t31G!t3/!uM+7!ut%Hp!$P`%GI!t=35!-S&$Hf=!sd&5!sd,6O2SGJ!w82G!s_&6f>O2SGKQ1Hf?!uo+!sb+!-K-$2SGLf:Q?i!s[&8!1uU$Hf@!u<+!sX+9!sX%f1f0O4O!-}{$!#I^$fSGMQGKQGLQ:}!#Df-SGN!t\+?O2SGO!t&/!t\-:O2SG!%OQ$GQf9!t_/!wV$RQ1HfA!tb5;O2SGS!s^%T!th6qSGUQGOQGQ!th4V!wW,;!{t&Wf!s,$X!t;/<!{w&SGYf8!tf%!s@&=!s\&ZfB!vR%B!s?+FpO2SG[!vK8mSG\QGXQGY!ta4]Q?i!xk09fA!t%%!t\'9Q!vD%O2SG^O1SG_Q2^QG^!#:#$!vh$fBO2SG`!t_/:Q!vB%Q:}Q!s@%C!up+!vi+<O2SGa!xP$5!1wL$HfD!u{+!sM+=O2SG!$FA$!u5'f0!sV$:}Q59Q:}f0O2SG!#z5$!#z%$!0iX$d!u{%f0O!/+]$nQG_eQ?t!#Bx%!#z&$!#yp$fSG!sT%gQGIQ!s2'p+01^O6SG!vg%jQGFQ!s2'!sB+f!s6$lQGCQ!s2'!sB&!s3$k!tI%!tS+l!wZ%!tc,!s+$qf4!s6&r!s+$sp+01_!s9&!1Ib$K!s9&Q!#A?7iQFz!#i=&1O2ei2y2H!1&J$!1A6$Hg03=oSGgQFsQFqO2efZO6Q!#BZ+o!#BZ$GhQFqf`f;Q1CQFvQFwQFxQ!#@P4h!#@P2h!#=_+!,|f$Gi!#3,-FxQ!#@M$F|Q!#@-4j!#@-2j!st,mO!#821F|Q!#?y$G0Q!#=|%!#4:&0Q!#<[$G7Q!#;B$G7!#:s'!#:6$!#9Y70!#9Y20!z>,3O!#9Y6QG>QG@Q!#8a42!#8a,BO!#8a3GDQ!#8043!#80+!tM%3Q!#6d3D!sd$GQ!#7W44!#7W+GH!sZ0GQGMQGNQGUQGVQG\Q!~O/GRQGTO2SGjO1SGk!uJ$j!~5,9!~5%l!~5/9Q!}f%!~5$l!~5/:Q!}Y%f4!~$3!~O->O2SGm!~$:!}v&q!}vAk!}v=!sZ%!}v%!s2&!}Z+!0pQ$!}v%!s2&!sB+p!s6$!}v%!s2&!}v~!}v;hQGi!}v/!sY$!}p&QGgQ!}M$O2ef5O6O6Q?b!#M8';O3g03?!,J1%2Lfaf<fZf5O6Q!+6<&2Lf<O3!#x]4!|z&l!#L]-l!#L]-SGq!ys$?bQGqf=f=O3!$qu$g03@>Q80Q!2'}%[O1SGrQ2KQG!,2p'Q2M!s4-O2O3SGsO2Q6}O2SGtO1SGuQ1!'%g3NQ1hO1SGvO2SGwO!$rC'SQ1:QGwO2!sW%!sU&GtO2QGw!$nU+Gu!s5&3FQ1!0y6$3AEQ1AQGrQ2JQGsQ1a!$LR'5O3SGxg03AmQGsO1!$nl'GxQGw!$nl5Np+02M!vr$!wE$p+02Jp+02Ip+02Hp+02!w8$Fp+02Ep+02Dp!$oK[!%KQT2O!'TX&!tnM!$0A+nO2SGy!s6,mO2f>!'T`%=f<f!u7$!uAeO!~l$N!$Z;8!$Rc$!1Xg$O1SG!'S=+2SG{p+02MQ!&`f-!$SQ3!$j0,!'9U3G!'Se&G!'Se$G}g03C4QAeQGsO2SG~!$RJG!$4%+m!$4%$!&SM%!$6A+FO2SH!1iJ,E!%vn%H1!sL/JO2SH!,rl1aQEZ!sR&!'b|&GwO2SH!1if'aQD!'NV%H!0l6$!sv+LO2SH!'IY0B<!sE,DO!1ix,E!&\F%H7!sh/HO2SH!1iq3EI!sR&9QAI!tU-!$fS%H:!$8_>B!$p0,E!tP0!+V8%H;O4SH!tv-IO2SH=!tS4A!sU&>QBi!tS-!$uW%H?!v&1KO2SH@!t^63aQE!,t_%H!'S_%QGy!tg/Ds!sE&!-CJ-2GO2SH!$uN3E!%\;%HDQ>q!si-!,TG%H!+Wq-!{Y6>Q!{G0HF!{G5!$XD1G}O2SHGO!$XD0G{O2QHG!$XD2G!'S+AG!,Mh'HHO!$XD,!s^$HH!$XDVHEQ!&d\%QHCQHDO4SHIQ!wP+HAQ4UQHB!ws1MO2SHJ!sI'<Q!xl+H>QAIQ!xJ%SHK!yz<vQH0QH1O4SHLQ!|a+H3QBlQ!|4%SHMQH!'R]9FE!wt&N!$?'2oO2SHOO2Q!|5$!|$+H9Q>qQH:O4SHP!t+%Q!xQ%OQ!x2%NQ3Sf@!$Z;5GxQGw!'>>0Gy!~A&RQ!#;U4L!tU$QG!,%]$HS!#;W&SHT!%wT/!sO%n!$Z@%!sv%!%AM$HVQ!sR:!s{'W!sG$S!uP$WO2QHVQ8`QGv!#8b%O!'>-3!|>$!t,'X!$[9%n!s8%!#<0&HXQHW!#=-+HR!s5&!$]4$!uj%3SHYQ8d!ux'!sb,YQHW!#<l5!#9/$p!#<qR!$rLX!#<qT2P!%+Z7!{f2H4!{f'HJQHKO4SHZQ3SQ!yYAQ!%_mG!$qW0!s%%<3O1SH[!#;Q0O1SH\!s95]!#;f%H!%PD$H^!'=a/!'h+-H\!$gz0!sA/[!sA&E{O4SH_!#<B/!ub%!s2&!}I4!}8+HS!}'-!|r%!v<'!#>u52Q4kO1SH`O!#6J,a!vc5!#6J1H^O2SHb!#6J1HFO2QHb!#6J2H^!#6J@!u^$!#6J$c!#6J-!s^$Hc!#6JW:Q!&s&%!u|$9O4SHd!vQ,HN!yb$7!#6J0NO2SH!-+P&!#5d1AI!#5d'fO4SHg!#6M9j!#7b+h!zz0!t4$f@O2SHi!{+&SHjQ!#7b'!s+0!&9B+2>!$Om%SHkQ4UQ!#>1$l!#86/>qQH?O4SHm!x[,PQ!x4%OQ!&m11!$ia0HOQGwO3QHS!,F$3!&/82<k!#6?+n!sP&!,EG3!s[$!sP,!#6:1Q1I!sH$O2QH!'{t$:Q<kO!,EG0!sG%SHo!,EG%!s6$!#55'o!t+$!,EG0!tC+!,EG5;zO3SHpQ!,E7'!%;`/HpQ<k!#6+5Pp!#61W!$R9X!#61T2Q!#6+'!zG/!ye5H!,oD0!#Z@&GvO2SHqO2SHrO2!yj$QH=Q!yV%SHs!yY?!$w#H!s/%!'J0+Ht!#604u!#60&u!#60$v!$w+/!'\q-!sd$!&>x817O1SHw!sD$;hO4SHx!#KO;!~`2<l!~`'HeQH!-Ct%!us,!#EG4!#5{0y!v:5!#5{2!w,$z!#5{2aO2QHz!#5{3v!#5{Ax!#5{'{!#5{/vO1QH{!#5{W?QH!#EG&=QH>O4SH|QHJQHl!#5m-OO2SH}!sZ'!#5+0AI!#4z'~!#E9;m!#7&'I0!wH0!#5j$AO2SI1!wR-!t~6!#5g,?!#5g&I2!{C61!{C%I3O2SI4O2QH1O4!#7p/>q!#7p%O4SI5!x\%QQ!x=%PQ!'&=1!#6+&HpQ<k!#5y0Hr!,T{3!#T;-2Q!2Dy$O1SI!2lK&I7!$~d%I!-]=$I8O2SI9O2SI!$To$!+3r$=O1SI;Q3<QI;g03C`SI<Q1GfB!1TZ-=g03D`SI=fBf0g03EdQ2!&~/$Ag03FaQ<!,Ni$2SI>O3O2Q33!t$&?!%dg/!+9'$=QI=fB!+4b%G5!+4b,I@O1SIAQ6G!sx$SIBO3SICO!0wC'SID!#852HqQI!-@p$ID!+4I$20QGvQI7!,3v'G2!sO'!v%$!$ga%G!0KM$VQ!uu'Q!up%CQ9@!uq-QI=!s9%!uQ&!uI=C!uI'8!+60,1SIEQ!u>%FO2SI!&\c'!u>$EQIBQ1E!tT8!uX%G!w}$H!t_4IHf0!t^9IGO3i2z1!#d1$zQ2EQ3<Q3=Q!'9{$!t6'f!u00IH!ts&I!sy;!wG%g03GISIJ!u'$!x7&IAO2!s0%!u%&5O2SIKO2QIB!s%$!-mc$EQ1!'t5%SIL!sV$O1!s,+AQIK!#=;%IL!$>[%!sB%!+:>%:QIKQIAQ6VQI@!yL$WQ1C!s2&G5!+:V-21Q1LQ2@!yo/MO2QI@!y6&1!sC/3O4SIN!sf&!sr%!%l-$!u=%O!+:v'8!s>$!x;$2O8!yq$=QIC!uz&K!v^$!ys&=QIFQ1=!w5'bQ1=f0O2!w7,D!yA':!yA1P!sl%!{V'OQ2S!y%$GO2QII!&As,!}[&!vT$CO4g03Gf!s8%G5!$;W2jO2SIQ!$;Z,IRQ29QIQQ2CQIKf7Q!+?y3IQO2SIS!#fD%!+?y+!s`$O2QISO!-7g4IQ!+?y-!xA%6VQG5!w@$W!v~,I@QIO!w8&!x/%IN!+>}/I>g03I8!#3]$6Q1LQI3!}s$!&Dm-!#RJ0HrO2!~g&SITQ6[!~w+6!|l6AQIT!|a2!s9$!~BDA!x#'2!x#/!w|&SIU!#D]%!t=5:!t=5:!t=<!sn%!%t/$H!1;G,I8O3SIVO3SIWQ6^QHrQ2J!s<$!u\'g03JD!tA&W!xN$>O5SIXQ!ti/!s5$QI;!#E`2Qp!#EeW!$vpX!#EeT2R!#Tf8|!#E`+HkQ<lQH;!#=t$}Q!#>g&I5O4SIYp!#<m;!#E@9!#TW4>!s/:!#iF,!#<q$SI!-t>,SI!#U/3!s$3SI!#TJ$AQI\!#=G$]g03KSQ6|!#Tk5I[O!%>&71NQI!-tx&I8O4SI!-tG&!ut'!#TF4!2Ei+O2SI_!v;'QI!0P=,SI`!#EE/I]O2SI!-s]2HyO2QI!-s]3I]!#EE@I!-s]'I!-s]/!s^$IbO3dg03L?!zg$!t_%fB!|+&I4QIVO3!{P%QICQ1=!+7n5!#Ck5!yW/5QI!0Dg%H2QH3!#DG-I2!yg$1!#Tk0PO2SIc!sI'!#E>0AI!#E4%O!$|iB!#G61!{+0CY!{+-!sd8!t[+@!$}R&!#Ew42!#ar%O2QHDO4!#Gt/>q!#Gt%!#Tt&R!#3w&!+7t'2Q!+7t$0!+7t3I`O2SId!+7t$IdO1O;g03MQ!#9y'IRf7O5!$%4$Q1IQG!/g/'!#Cx%?uQI!,j[$!2lz&g03N]!#A1$IEQ1`!#D1%ef>Q?tg03Oo!sC%G8!#;#2kO2SIf!#;#-gQ29QIfQ6QQIeO1f8!#;%5fO2SIh!#;%4g!#;%%hO!1OA'6QQI!&gw$:O7!,5P$!#Am%EQ6A!t1$SIiO3!u;$Q>Q1GfDQG:!tv3lO2SIj!tv/k!tv$jQIef9!tq6jO2SIl!tq5k!tq&l!tq1j!vl$?tO;!$PE$!#?P$IPQIiO3QG:g03RJ!sd%QIe!39E$3SQSImQG<Q6T!1W<$In!#:y&Q6Tg011SQ1<QIi!#@0$of2Q3>O6!xF&1L!sa'!+Uw%g03T_SIp!z@&5!$:k$IqQ!s}-Iof3!sk,LQ1LQIq!sk,QIo!y'&!#C\/6QIMO2Q!$nv&26!t%&!1R[,SIs!#Ci%6!#Ci1g03UmSIt!vh$CQIsQIrO3O1Q33!,;]$IuQ1;!s1&vg03VoSIw!t;,8!t;&!+X[,SIyQIo!sC$g03X!#Cn$!$[s%Iz!s4&FpO2SI{Q33!$[-$!s-'IuO5SI|f3f2Q?i!td'yQIxO3!|D$!%4Z$L!s:$oO2SI}!tX+F!-x1$I~Q1c!$5<%2^!$Hc$J0O2SJ1O2f1Q?iQI~QJ1!#BY%!sr%3^!va%Ix!s1$SJ2!s}+!#GZ$!s<%3O2SJ4Q!%IG%!$,[%f0!sD$!#Q\$SJ5!t~%f1O6!wn&J4QJ2!wG&8!ss&3O4O6Q?iQ2^QJ0Q?t!s2&2^!s2$tO4SJ6O4SJ7O4!wm$Y>SJ8!sh%IyQI}QI|O4eO7g03Z@SJ9Q!w=,!sA$QIm!u9&9!wB%J:!z&27!zo2J!#HC-2Q!zj+:!sf&;!sf28!zj2J;!zjD;!zj+G!1[4-J<!v<&;!z]2Q!zX+J<QGW!zX$IuQIvQ!zC%GZ!sl/=!uw&=Q!yX3J=QGZ!yX2!sU$O2SJ>QG[O3SJ?Q!y8,!s3$!y8,J=!y8+GZ!xz&!$G}&=Q!y,%A!y,,J5!t@%!xr/AQJ!#M~&=!xr0!xP%Q!xK%=QJ=QJ>!xK'QJ9Q!uM0O4!uK$!u=,p+02>!wg&BQJBO3SJC!sG5!|~$JDQJDO3SJEQ!{w%F!$zH$?iQJCQJF!#OG%JB!${V$!sM$!s:'DO2QJ6!tx$?t!zO$[FSJG!t+%!$6V1JBQJD!+l-&1^g03\ISJHg03]MSJIQIzQ!~Y5!,HY$JHO1O3SJJO3SJKeQJKg03^QSJL!$7c72?!uq&M!s6+!$7f-JNfPfP!x/$M!y?/OQIi!sT%I|QJJf1f0fBQ3>O<Q?bQJNfPQI=fPQ6SQJOO1QIiO3O3!w@&2^!y>$SJPQ1cQ!s+%!w62@!td&QQJQO3SJR!sG5!wW%SQJSO3SJT!wW&UO2SJV!#4b%W!%#}%^QJ1Q?t!y?$SJX!wa$PQJWQ!s2&V!x2'RQJ!2&{&JQ!x2&T!x2-S!x21!z5%!x1$@!$=&42!$R_&=QGm!$b;82!$C7&!$Kv,?O2SJY!$b;6JQQJS!$b#,Q1^QJHQJI!#8S3!y04SJZ!sT'ZQJJO3O3SJ!}j$\eQJ\Q!y44!zU&!{c&!t^8!uY1!u6+@O2!$dH;2A!xF&]!s6+!$f\2J^p+02bfR!z3$!-e&,SJ_!z3&A!z3$[f3f0fF!z3,!s_%QI=fR!z6$_!z6+g03_\!$@Y%cfS!#Sp%!tP%B!$@K$!#7^+1SJ`QIifF!$A7-cQI=fSQ!s@$!wA$I=fT!sn0C!sn4!#AS$1=!yS$=!0C5&1=f0QI=fU!sd0D!sd9!$Ae&Q5}!tT%!#f&$E|O2SJaO2SJ!#Hh$V!$B1$`fSJcQ19f0g03aKSJd!$@N$b0SJeO2SJf!v&$bUSJgp+02dO1!#u:1<k!sv+Q!sq$!tH&dQJaO2Q!sw$f0O2O3Q!si9C!$w~+cO2SJ!0+6&!sv+9@!sl%!-}/$Ji!sp6!'@U%!uh%!t]1f0Q!sY8!u6'!s>%cO1Q!#xB,!sS6S!sS0O2!t+%!t@%Ji!vD$c[!sD'!$-}&JhO2g03df!s?-LQJhQ1IO2QF7QJh!$D0,!ue%!#\;'Jh!va$O2!u7/c!#]n$!sW/Jb!sG6Jeg03f4O6!#M`$!tv%F2O3SJjQ6!{_$c!%do&!tO2JjQJf!sv/!#xw5!uG$e!vC$!sK$p+02bp+02ap+02`p+02_p+02!t7$]p+02\p+02Tp+02Sp+02Rp!#['\!$Fh1Cp+02Bp+02Ap+02@p+02gOQSJk!#RP<!#R\1!$>V$Q!3%r%!#R-+^O2SJl!sO-!3+x%Jm!sL/bO2SJn!#Rs;S!#qo&JoQ<!ss/!+Pa$SJp!#U$0dO2SJq!#Sp=fS!#Sm/p+02\O2SJr!t&-J!t&&s!sL/`O2SJt!tw<!%uV&SJu!$BT/H=!s=&v!#VJ?c!sp,]O2SJw!sh-!+lt%JxO4SJy!sO,aO2SJz!t`<!%Tz&SJ{Q3u!sv-!s='|!vY1cO2SJ!#WKB!37d'J!32-%!#WN/F!$:B&K0!$C$-H!&TY%K!$Gu/_O2SK!$Gu3Ic!sR&3!$C$/H!2;`%K!#X7%O4SK5p+02fQ!#^$$eQ3Sf2!$K,A!$#Q'!'?:4K6!#`D%K6O2O3SK7g03g:!#~|6!'?91!$SE+!s4,!$6N$|O3SK8!#`F%!t}'!#5u'!u+5O7SK9!#`,/K7O2SK:!#`,1I_O2QK:!#`,2K7!#`,@!tY$O4O2SK;!#`,-!s^$K;!#~LVK4Q!39n%QK2QK3O4Q!yY+J~Q<lQK!#_Y1eO2SK<!sI'yQ!{#+J{QAIQ!zS%!|5;4=QJlQJmO4SK=Q!#3='JoQ41Q!~i&!~\@p+02U!{%'K>!{%6G!{%+?O2Q!~a$!~T+JuQ>qQ!~$'O4SK!#6-$!%,$$fQ3Sf3!#~F5!#8h$!#9A'dQF2O3!#8u-dO1f0O5g03gfQ1GQJkQK9g03hlSKA!to$:g03iFSK!3rb&!s/]=!s%$c!xl$!xOG3Q!3?j%!v_,gO2SKC!vx6X!vx+D!sV/kO2SKE!wV3J!+{E%KFQ<lQJ~!y=1mO!~x2gQ!yL+!tA/V!tA+GO4SKH!s@,iO2SKI!xt<!+/e'KJ!z6${!z6@:!s_,fO2SKK!sx6W!sx+L!u@/jO2SKM!tV<[!s\+NQ3}QJ!'R802lO2SK!+dD9Jw!w_-!{'0O!#gV+K>!su/hO2SKP!t[<!+6T'KQ!{P$!%ga%!#g~$o!zl&m!#4i$nQ!+~^0!yb$M!sG$!u/$p+02k!uw$p+02i!tL$p+02!sj$!#A9$f8f7f6f5f4f3f2f!s}$!#@~+[p+02Zp+02Yp+02Xp+02Wp+02Vp+02Up!#AI:!$]F$!t|70!}S-3Q1c!%]M72!#JC&!'T,+2MO2SKR!#NS9!$x>&K!sV,N!#NS>O!#NS$KS!s6+!#NS1p+030f0!tq&!#M&%!s8,!,wW$0O2SKTQ1c!%Fz%0!u%&!%Fz%2MQ!%]g&!#DN$K!%^s1!s_1K!s_,N!s_2J!s_2!%:#$0QKS!#j5%Ie!#j$,KUO!%,v&!s$$i2{2m'!sc${O2i2|3a7!s5%|O2i2}3a6!s5%}O2i2~3a5!s5%~O2i303a4!s5$30O2i313a3!s5%1O2i323a2!s5%2O2i333a1!s5%3O2i343a0!s5%4QK0Q!#6F&!#68~!#680JmQ!3JX%QKKQ!~r$!~e+KNQ<l!~J'!~=3{QJq!}m$SKVQ!}c+KQQAI!}H+!#4U2KHQ!#5B'KJQ3r!#5#%Q!#6v1KF!#345N!#;9'WO2QJ~O4Q!#8,'KDQ>qQK3!~g/n!|i&l!|i%mQ3Sf:!~g7!~bGp+02dQKW!~h5!~c`p+02O!~h%!t}7!~hI!~86LO2SKX!~h:J!sV&JQ!#337!w5+!~^%Y!s6+!~^52o!~^3!s8,!~T4!}s-L!}s,Np!}s6!s_1J!#357!s_$I!~T;YQ!~A3!~;'!~4'!~,'!}~'!}w'!}p'!}i'!}b%Q<k!}S^!}JSxQ!3\/%QK<QKGO4!|E0<l!|E:3pQJ}!|$$SKZ!|'0AI!|'+!}J4!}t149!}t&Q!#>L1KN!}J6M!}J+[O2QJo!#3L$!sW&LQ>qQJm!}J/m!{K&k!{K%lQ3Sf9!}J7!}EGp+02cQK[Q<k!}K3!}F`p+02N!}K%!t~7!}KI!|s,!}K+KO2SK\!}K:I!sV&IQ!}n8!w6+!}K%!#dX&M!}K7n!}K4n!}K<!|j-K!|j,!wI$I!}K@I!~+8!s_$H!}K;]!}KjfV!}BU!}9SsQ!3a|%!#;,&!|40<l!|4:47QJn!{o$SK^!{r0AI!{r+!}94!}c13f!}c&Q!#J71KJ!}96L!}9+_O2!~w$!#KI+KG!}9$x!}9/l!{9&j!{9%kQ3Sf8!}97!}4Gp+02bQK_Q<kf\!}91!}4`p+02M!}9%!t~7!}9I!|a,!}9+JO2SK`!}9:H!sV&HQ!}\8!w6+!}9%a!s6+!}96m!}94m!}9<!|X-J!|X,!tX%!}9@H!}r8!s_$G!}9;a!}9bQ4g!}2L!#TrR1Q!3n9%!#:d&!{|0<l!{|:3kQJz!{_$SKb!{b0AI!{b+!}%4!}S13z!}S&Q!#Q,1KQ!}%6K!}%+cO2!~g$!#Zm+K>!}%$!/sR-2k!{%&i!{%%jQ3Sf7!}%7!||Gp+02aQKcQ<kf[Q4g!}&/!|}`p+02L!}&%!u#7!}&I!|R,!}&+IO2SKd!}&:G!sV&GQ!}M8!w7+!}&%e!s6+!}&6l!}&4l!}&<!|I-I!|I,Kp!|I6!s_1G!}c8!s_$F!}&;e!}&ZQ>a!|zC!#:tRpQ!3s`%!#:D&!{l0<l!{l:42QJt!{O$SKf!{R0AI!{R+!|q4!}C13o!}C&!~4,!sB&D!|q6J!|q+gO!#f05>q!#f0%!|q'j!zp&h!zp%iQ3Sf6!|q7!|lGp+02`QKgQ<kfZ!%9`%!|r+!|m`p+02K!|r%!u$7!|rI!|B,!|r+HO2SKh!|r:F!sV&FQ!}=8!w8+!|r%i!s6+!|r6k!|r4k!|r<!|9-H!|9,Jp!|96!s_1F!}S8!s_$E!|r;i!|rRfU!|i:!|`S|Q!4&q%!#9{&!{[0<l!{[:3v!#nH&SKj!{A0AI!{A+!|`4!}2146!}2&!}{,!sB&L!|`6I!|`+kO2!~F$!#nX/>q!#nX%!|`'i!z^&g!z^%hQ3Sf5!|`7!|[Gp+02_QKkQ<kfY!|`&X!|`'!|[`p+02J!|`%!u$7!|`I!|0,!|`+GO2SKl!|`:E!sV&EQ!}'8!w8+!|`%!$Cw&I!|`7j!|`4j!|`<!|#-G!|#,Ip!|#6!s_1E!}A8!s_$D!|`;m!|`JfT!|X1!|OSvQ!4/w%!#9Y&!{J0<l!{J4!#vQ1AI!zw+!|>4!|h13j!#x5&!#qZ+!sN%G!|>6H!|>+nO2!}|$!#xS/>q!#xS'!|>%h!z<&f!z<%gQ3Sf4!|>7!$/~KQKnQ<kfX!|>&WfV!|>%!|9`p+02I!|>%!u$7!|>I!{f,!|>+FO2SKo!|>:!%Ym&DQ!|a8!w8+!|>%!$LO&H!$Bl$Kq!$Df&Kr!|D'i!|D4i!|D<!{c-F!{c,Hp!{c6!s_1D!|}8!s_$C!|D;p!|DBfS!|<$!|34!#}9%!wX&e!wX%!#}A2!yZ,!$6UKQK?Q<kfW!yZ&VfU!&Yu$!yU`p+02H!yZ%!u$7!yZI!y&,!yZ+EO2SKs!yZ:!y<'CQ!y}8!#AJ'!yZ%t!s6+!#6r5h!yT4h!yT<!xs-E!xs,!s[$C!yT@C!z58!s_$B!yT;t!yT:!$S:'4SQK9!xu,!xpGp+02\QK0Q<kfV!xu&UfTf!xf$!$<[d!xu%!$2NCu!xx>!xH,!xx+!,OE$!xu7!%ft&BQ!y@8!#=_'!xu%v!s6+!$Q6-Kw!xx'gf2O3SKx!x{0!s;&yQ!#zd'2O2SKz!xO,2p!xO1D!xO,Fp!xO3SK{O7SK|!se2B!yo8!se$A!se1}O7SK~!y<&2QKv!y<$SL0O2SL1O2SL2O2SL3O2SL4O2Q2S!y>$u!$Py$KxQL4f4!s1$yQL3f3!s1$zQL2fC!s1$|QL1Q?xQKwfW!uQ&!uK%K{fNf6!&A&$2!2+i%L5!$]0$!s9$!&On4E!&On6L6!&Co42!/C,%L7!sv,I!&Cr32K!&RZ6L8!&CuGlO2SL!/Kv$SL!-^G%QL9!&Cx:nO2SL;!u68<!u&&!+{A$SL=!u&,KO2SL>!u}3M!sm8?Q!&Zy+!|k%?O!&ZyfL5Q!w%2L7Q!vC>L:QL<QL=QL?Q!&Z1,!~R,=!&Z1w2EO2!&Z162E!&Z1$L!&~r$QKp!$q3$KqQL@!sY$!&Ym&!yu&SLA!wG,E!zC5G!wD8B!zC6!yu%SLCQL>!z93M!z98D!z9?!yU&SLE!z+'!,#z:30O!&Ym7L!'gP%!yX&SL!,ZH+2M!u`5O!sj8H!+p~9!,6?3!-bF':kQ!-c6-LI!sP&!s/+!-c?>HO1O2O3SLJ!st,!-c<-LK!st'!s/4!tX5@D!,8'0LO2!s7's!tr&!t$+!ts3LI!-coO!s+%@Kf6!-cu,!,8d$f1QB|!,'/D!-cb_!,7l'O!1idw!-`~+rO3SLLQ!3|B+5O2SLMO!-alLLMQ:JO3SL!-bO0!u/y!ty&!-ai'LO!,/7I!-e]'B~O3SLPO3SLQ!u#~!u#+!t3$!voJL!-h00!t`E!,>YE!tI,!,1xc!-d6\!{5+!1m,H!,?}<w!&dAO!-hcWU!wJ$!|/'Ff!2iy+!|aI!&Xc$!$zw$!-e+5O8SLR!&e^qB012V!#7~<!-e/+!0;w$!-c~'3!-dP$LS!&IJ$!s:$6!&f#$3!sP14!sP&T!&f1/@Y!,&{$!sz1:?O2!&GZ$!s7$8!sM%!sw%!,Bx$9O2Q!202+!$V,$f:O2SLU!&2v$cQLU!59D$!sV$!sA$V!&Zi/9!#J-$f:O2O2SL!4~z&Lf!&?O$!tL+;!wP$QLW!#;P2!#;V&X!s;5!s+8!&h$I!s+$V!&h-'R!&Q}$LY!s6&Q!&Pn$LZ!#B2'Qp!#Mw&S!&hA$P!&$C$9p!%>t&!s5$>p!$b~&Dp!#J%&J!,,Mf!&hF'KrQ!#BC$!&h$3?iQK~QL0!#I~0Bp!#ck$}fOf6!#E=`!#Fw+Mp!&A]$!uNf!#FwiP!te+:!#FwxF!#Fw9D!#Fw%[!#Fw4[!#Fw&LAQ!#F91LCQ!#E]=LEQLFQLGQ!#D5L!#C?'@D!#C?0\!#B7&!s/=!#CH7!#Dz/]!sY'!s/8!#C6G!,TR2!/#c$!#B|~!2+$N!#9y9!#@FB!2Bu$!#B'~!#B''!22RR!#Ar$^!tn~!tn+^Q!/&OL!2FG%!#ArL!#@~D!21+,!#=I~!#=I@!#<w-LS!-{E/!#=?3LT!2+X/!#=568!#=5$!&}/-!sM$!/81$5wQLVQ!#;Z{LYQ!#;@$Pp!#;@6O!#;@~!#;@A[!#;@6f!%J3'!s$9!$zk~!$zknQK9OReO4OBi353sfEpB2135i364Heqm!s4$6i372m0!s2$7i384WM02!s4$8i394MU!s4&9i3:3dWD!s3$:i3;3MU3!s3$;!s9'<3dSC!s3$<i3=9diet_hull!s9$=i3>3dHd!s3$>i3?3dH!s@%?i3@3dHa!s3$!wp$3!x6$3!x6$3!x6$3!x6$3@i3A2CH!s2$Ai3B3MI!tl%Bi3C2HB!s2$CO!s-%5!s-;!s+$!u+%!y_$39i3D4CSL!sr%Di3E4CSL1!s4$Ei3F3HC!sA%Fi3G3PC2pB013Gi3H3WM!s3%Hi3I3MU!s3%!~c$3Bi3J2c!~u$3Ji3K2c6!s2$Ki3L2c5!s2$Li3M2c!s\%Mi3N2m!s2%NOaQEr!%`y+OB!u;7!+?VB!{6$xn0112101!+S~$f0!4J}%!sJ%1OBQDJg03i`SL_p+01NQC|!'$a%!#\8$SL`QC:!'$Z2!5N`6SLa!''D5!5M2$SL!#_0%!s9$!#fS31!5M06SLc!#fSG8O2SL!'E2%Le!s}&Ld!#fS::!#_M9f!u#&!#Js$SLg!u#,W!#_M31!5Jx6SL!%3L$!-c{T!4[r,!1&GB7SLiQ1CQ5hQ3A!#7:-SL!'Ch%Yp!,[<$!s[$!#Gta`Q!xC2LbQ!w]>LeQLfQLgQLh!#;+8!,cZ,!,pUD!,b<f!,o4DC2!#VZM!#XDE!#UP+8SLk!#>{e!#>u?5hQ:RQ:QQ1cQ:=f9!';C$!#Sg+Q@[!zc'SLl!#=l]!#RB11\!,5u-[!,5u'!';:+!'ZV+!zO%p!,Ln&Np!+VE&TO<!zceO4O6!#8:>!,Xl6!vp$w!#5q9!sJ%1OBQ1L!-M0%G!3J>$!-II$!%q9,Aug03joSLmp!-]Q-!'eF%!td;i3O3PC!#9W$Oi3P4CPV!s4%Pi3Q3HC1pB013Qi3R3WM!s3%Ri3S3MU!s3%Si3T3MI!s3%Ti3U2b!#9_$Ui3V2b!#9_$Vi3W2b3!s2$Wi3X2b!#9S$Xi3Y2m!sb%YOcQ>z!#9_-!tx1Q=Tg03kXSLnftQ>DQ!0hr1>FQ>G!3Np%HwO2SLo!3Nk+Hw!#Zi&!3SG%!sH%p!#632qQ!3Nn-Hw!3Ni3LrQ!3Ni-!sh0!sF$s!#8v>>!,t/-Q>!,t,/?;!t[1Q2X!0h~%!sG%f|!#8H0!/ns%!s[2!#8BW!-tF-!0:V;!#NZ@zQ35!3#H,A!#c:'O7SLt!-uBFA]!#K;,!vw$O2SLu!~s/!#9J$BfuO!-NUqO2!|0,!s8$!1=1A!u+$X!}j:!sJ%1OBQ<LQL_fhQ;sQ!2t`$OO2SLvQ:F!x70j!#=V7w!#@O1f!'S/$SLx!x~&n!#@I0fp!#@F7y!#@FF1RO2SL!0N7$SL!/h3%QLz!#@F9!5en$!u&6|Q2Xfp!sm&}!tv&p!zv2r!sa8~QLiQLjf0fsfd!#>ohvQ!vc2LxQ!v->L{QL|QL}QL~!#:~8!32:,!31aD!2^oD!/U/E!#>MD!3,T+!#=v~!#=v%wQ!5a7+!#jR%3!2Zz&cQC5f9O2Q!#=pkfu!22f't!0w>$rfufvftfsfafdfgfifm!#=L~!#=L'!2Z$5!vF$R!~`:!sJ%!#=L'f_!3[p$^!#=F/8[QLm!3uF+!#=>AQ6=QLnf[Q2XfZ!#8d-Z!|l2\!#8d6!#3P1`!'Q<,f`!#3M1b!'Q66LoQLqQLrQ!#:~@!#3#'FO2SM0!#;3-M!/j3;HO!29<:d!u_/!#M[1ff!#;Ek!41n,!#:IH8<Q!#:72fhf[!#:4~!s8$!4vi%!s2-!4w%/!to$E!zR:!sJ%1!#Tm+i3Z3RA!#Bf$Zi3[3CSL!s3$[i3\2PW!s2$\i3]3PF!{U$3]i3^2PC!s2$^i3_2H!sK%_i3`3H!sK&`i3a2H!sK%ai3b3SPD!s3$bi3c3SH!s3%ci3d3H!s@&di3e3PPH!s3$ei3f3PP!tf%fi3g3PP0!s3$gi3h3PH!sM%hi3i3PH!sM%ii3j3PH!sM%ji3k3CPV!s3$ki3l3C!tC&li3m3HS!tv%mi3n3CHS!s3$ni3o3W!s@&oi3p3CW!s@%pi3q2S8!s2$qi3r2S!tN%ri3s2!sW&si3t2M!#Ya$ti3u3jsl!s3$ui3v2fp!s2$vi3w2fh!s2$wi3x2p!s>%xi3y2p!s>%yi3z2hs!s2$zi3{2w!s2%{i3|1!s1%|i3}2t!#G|$}i3~2t!#Z]$~i402t4pB0140i412t3!s2$1i423s11!s3$2i433s1!vF$43i442s9!s2$4i452s!u\$45i462s7!s2$6i472s!t<$47i482s!t<$48i492s!t<%9i4:2s!t<%:i4;2s!w[$4;i4<2a!sn%<i4=2a!sn%=i4>2a!sn%>i4?2a!sn%?i4@2a!sn%@i4A2a!sn%Ai4B2a!u7%Bi4C2s!s2%Ci4D2s!uB%Di4E2t!sV%Ei4F2t!sJ%Fi4G2t!sJ%Gi4H2t!w;$4Hi4I2g!s2%Ii4J2s!s2%Ji4K2ra!s2$Ki4L2fc!s2$Li4M1F!s1$MpB012Lo").
Qed.

