(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 639d85cbb6e54b966b533ae3e2dcefc1 *)
(*                    (ASan deflate() header stages, footprint form;           item 2a): NAME's inline flush_pending as one piece, the instance of DeflIfpA.ifp_stmtA r1 at +0x1784 -> +0x18b0: DflA6a_V's fnaA, _tr_flush_bits, fncA, __asan_memcpy and __asan_memcpy's return to the join (fndA), against the model's flush_pending. The copy writes no frame cell, so the instance carries any frame-cell fact FC the stage needs (a Section predicate kept by every change that keeps the frame's cells, and holding NAME's two total_out spills at SP + 48 / 56). Kit: DflA6a_1's (                 ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DflA6a_W () := KReplay.lz_vm "#%-OC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF!szi!ty+4SPLDC9!sxT2E16MemRel4cell!tbg6Segs6a8s6a_segsC56Stdlib6ZArith6BinInt1Z3add!sC=sub!||>Z!|2/!{B23nat!sEC1!tG=div!vgY8DSLayout6p_strm!t1=pow!}P25Logic2eq00C8!}HUPropExec4getrK!~vD1K!tL74True01C!se@4BvWf!v>Y:SymEx2Expr2z!uw93and00!vW<2lt!y&@!xD=2leC!#5@q:ds_pending!t%s<cs_avail_out!t's7ds!z]%!s~r>!v-,!u,$!{d<mul!tJwlit_bufsize!wVwtota!wV%!{cX7BitsLib2BR!#;;qFd!swrRZ!v^s9ds_window!{3wprev!s~whead!v$x_!zbxds_hash!t'$!#9T9x00I!z|U4LibA5ExecF7mstepsF!#:Damkst!#?Qm7s6a_romC>!sye8DflA6a_W3FXG4Walk8fn_tower!#Gs;4bool00!~wY9!#;\$Tac6reg_in!#@G;4lis!#@g>!sF%1K!tuA2!#4n`6BR!#5[\!#AX';dsl_scalars!sqb:dsl_arrays!|af9TreeM!s0$tree_len!toc9dsl_pendA!#Hn_9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#>q'bufC!#DA7notK!#Q}B2!v2`5cell!xUc8p!#;%l6ZIface7arr_len!sxrget!#LOdpre!#M=ehea!zI[Z!#3Q&z!#3Qc!sq'9zsl_inpu!#:;g<DeflBlkApi6a:zsl_outA!#UNh!#C4+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_fact!yfc6zp!#Lx?6of_natC!#54;length!#Qoscs_out_!}x]!uW'5zp_in!tns8cs!}<m!xH,5dsh_K!szq9dsh_flush!#aXq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twwfr!s|r!}<&s_amem!u{k8amem_rng!{\V3D6S3DS68ds6!#A/^!|H'8z!#Aw%I!#_p<0I4!#3?%9micromega:ZM!s1';!#3T$!tJ$!#lX=!#J4$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_soundK!#jZ:!#RZB1!t:A=!t:0!sR6!{z&4f!ze5!tS&or!|yB3!sD@!vpF5!#s>gRtCellsA9rt_c!s0$!#6dcShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!#;M14rwin!#@@p8apart_ij!{E6;ZifyClasses;rew_iff_rev!#TF2Peano2lt!siB5mkrel!#7u;3nat!#rJ44Znat5Nat2Z6inj_lt!#4ZH5!#=#X:FillWinMem5!v8$!ub,5Lists7ListDef3nth!#:8<prod!#a7W3D6S@!#M<,_free:zr_!#A7%K!tAA1!#Uql3arr!u7_Slow6_1!u7$6wf_lbs!zxr!#]P$_i!#MF;3fst!wJk3ZRF!t7=snd!#{m@;bv_unsigne!#qUg4DS6a<ds6a!#yj'!s|k@!s|/_o!#N5h!t$6buf!#G[a=zsl!#{^,!ssa<zsl_next!srf!tg$!#xo+!#UF:8eqb_spec!#3O;7reflect!$%:=3eqb!#q3U7CatExec6wbytes!$:S:?!s<26BvBase=Z_to_le_!sc$K!#5z96Forall02I!vmX6!#op$8sidecond!#p`Z!sn+c_deno!xKZ!#qN+3mkE!~i=app!t/c6NoVa!#hOZ!sm,2F!#t1c3F0'K!x'i5!snY!$2C,4e!#L=$!t^i3!sn`6!#<~$01!uLj3!snj:!snj1!w+j1K!$G4?5Instr;branch_!sXZ2!{Lc=symex_read_le!#s|78eq_ind_r!#ETH!$9/<6modulo!sF<9mod_small!#GtA9and_morph!sOB6eq_if!#vK88!#IH$f!t;C6mkapp2!sLB3in!#Je68ZifyInst7Inj_Z_Z!#JFDapp!#J#=9is_nonneg!sp69SatDivModCZ_div!sP&!sW'!w>;>pow_pos!sNC:pow!sJ&K!#V;?!#_u/2!yMD5Psatz!#\x7!sO82!tLN!#VDE4!$16^3rdnC!#3~b2ed!#}mC1!#@5Rbytes_le_to_Z!xB<7div_mo!$J[<=mod!y3$boun!sMBneg!sM25!{l%PreOmega1Z;div_0_r_ext!sL>mod!sL'!y+K5!sOK7!sOK4!yR>3Pol!$W#>1Z!#d@G7!#^y75False!$U%i!#\,$Sym<sh_!#X@$sub!t%q6sh0_rd!#G3B1!#FC_9scs!#FDh=!t^%_of_rev!#dq73and!t~[!t7,7pins_okI!#@$h0!#3pdvv!uJc8vb_go!#Hre8f!soj7rg!so$I!#FTf!#N#`7flat_ok!sk`6sok_ok!#8?J>Riscv!sE+8store!tR\!vu,>!#DI$!su'!#4X2!#d$%e!#c>Ee!#A+A7!#e7%!#Dh<to_na!~Vd8!y?&!z0W!$I0,6acc_in!ska<rng_acc_litZ!$H<x3FRz!t$|s!t$|f!t$y4FRzd!t%|s!$<jY7!z[%F7accs!}k\!sl'8run_accs!#Qy_3cfg01!#6L_5aview!$O-d;entry!$og$!v9a<symexF!#{|%!uR_9sym!$qI%!vCa6s!uT$00K!slg!#Z,j4!snj<I!w'j!#=$`3run!$v7=N00!#n|@5bv_eq!#>S`regs!#>Sd_reg!#Abdchang!$QkZ!sn-sr_pi!$U#Z!#3+&sr_id!v5ainv!vyc4s_pc!sh`9mem!#Ka^!v-+_logC!}6c6szwrap!#^476!#`[$!#Oef<FlushPendF6a>!#ow&_sx32a!$3]9x01!#bA;tra!yeb6s!$T?]!{A,:!$ar$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_T. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_V. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflIfpA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 336).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).
Proof. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
(* r2: FRis's bounds are shadow_of terms over AddrA numerals; computed before lia (11-15 had literals) *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
                              (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof. scalar_headD (dsl_upd_status s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof. scalar_headD (dsl_upd_wrap s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FND" g; fail end.

Local Ltac open_z HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let MF := fresh "MF" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & _) & _); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & _);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in let B47p := fresh "B47p" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  assert (B47p : PB + PBL <= 2 ^ 47) by (clear - AS5; unfold amem_rng, SHB, HIGHMEM_LO in AS5; lia);
  unfold ds6_SIZE in AS1; unfold zsl_SIZE in AS6;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

Local Ltac open_fs HDI HSPL :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & Lp & Lh & Ein & Eout & Hao & Hol)) & _);
  pose proof HSPL as HSPL0;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L96 & L104 & L112 & L120 & L160 & L168 & L176 & L184 & L192 & L200 & L208 & L216 & L224);
  unfold cell in L96, L104, L112, L120, L160, L168, L176, L184, L192, L200, L208, L216, L224.

(** * __asan_memcpy's return (+0x1810): the five field stores (and pending_out again when the buffer empties), with
    a3 = strm back from the frame, to the join +0x18b0 *)
Definition fn_tower (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

(* zlib 1.4 (                  , a14.dis +0x1814 .. +0x18b4): the return is +0x1814; len is s9, s1 = &s->pending,
   s4 = s, s6 = &s->pending_out, s5 = &strm->next_out; &strm->total_out and its shadow come from NAME's spills at
   SP + 48 / 40, and s5 := S + 16 back from SP + 56 *)
Lemma fndA : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> SPLD S p flush sp M0 ->
  cell s6a_segs M0 (SP + 40) 8 ((strm + 40) / 2 ^ 3 + 2147450880) -> cell s6a_segs M0 (SP + 48) 8 (strm + 40) ->
  cell s6a_segs M0 (SP + 56) 8 (S + 16) ->
  getr regs 2 = zw SP -> getr regs 20 = zw S -> getr regs 18 = zw 2147450880 ->
  getr regs 21 = zw (strm + 24) -> getr regs 22 = zw (S + 32) -> getr regs 25 = zw len ->
  getr regs 9 = zw (S + 40) -> getr regs 27 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 19 = zw ((S + 32) / 2 ^ 3 + 2147450880) ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1814)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate + 0x18b8)) : word) (fn_tower M0 X len) s6a_rom)
    /\ getr R 13 = zw strm /\ getr R 21 = zw (S + 16)
    /\ (forall r : reg, reg_in r [10; 11; 13; 21]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DflA6a_W ()) [] "#EGUp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007=S1Ef3f2f1O<g008TS1F!sY>Q1Ef3O8g009hS1G!sP,5flush!sN$f4O5g00;:S1Hg00<<S1If5g00=PS1Jg00=mS1K!sQ$g00>JS1L!vI11!s+$!vt$MO1S1NO1!uu%O!s,%PO2S1QQ!s],!sL$RO1S1SO1S1TO2S1Ug00>hS1VQ!s%7g00?GS1W!sw%XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^Q!u+$?fS1_!s1%@CS1`p,1pO1Q!t<%ag00AIS1b!td'!x]&c!s6$1!s6+dO2S1eO2S1fQ!um3!s%D1!s%O!t?&gO1S1hO1S1iO1S1j!vi%!s$MS1k!s,%lO2S1mO5Q1HQ1If6Q1JQ!wK0!tr+!tH&nO1S1oO1S1pO1S1qO1S1rO2S1sQ1^Q1a!sq+7!sq7!u-$t!sp%uO1S1vO2S1w!sa$Jp,1S!sU$!|R$xO2S1y!z2$AfS1z!|M%B@S1{f:g00CAS1|Q15Q1cg00CdS1}g00D@S1~!s<%O2dO3O2g00DcS20Q1QO1S21O3Q!ss$Q1{f;Q!si&LQ!z#$22Q1}Q!sg%22!sg&Q20p,1SO!s`0<!s`-!v>%7O1S23O1S24O1S25!sp-5!sp,Q1lO1S26!sr/=!sr-NO1S27!sb-7!sb/JQ!z_,LQ!wH$28O2S29O1S2:!s{/>!to4!te$;O1S2<O1S2=!t3-=!t30!wN+:O1S2>O2S2?O1S2@!t-/?!t--1Q!y$$2AO1S2B!s~-B!s~,f;!v_1@!sf,!vT%C!s^-C!t^6TO2S2DO1S2E!sn/A!tV11Q!z`$2FO1S2GO1S2H!s~-H!vk2_Q2DQ!}o$2IQ!{r$2JO1S2K!t0/B!t00!t{%LO1S2M!t$-M!t$5?!t$&N!t$&OO1S2PO3g00EgS2Qg00FBS2Rg00F^S2Sf?!zk$G<S2Tf?g00GXS2Uf@O1O2O2Q2RQ2UfAO1Q1bQ!#40%iO1S2VO2S2WO2Q2QQ2TfAg00I3S2Xg00JPS2YfB!|~$2Z!sk&Z!sg&!xH%[!t'%TQ2Sg00KhS2\fCO1!s:%1JQ2\fDO1fC!tj$MGS2]g00MdS2^p,2ds!zH&!{c$_O2S2`!tW'!sw%OCS2aQ2YfE!tS%b!tS&b!u<-!zR$cO2S2dO2O2fDQ!#;2KQ1EfHfGfFO<Q!vp$P`S2eQ1IQ!#7,51!s+1!s//1Q2A!#5v/2f!s,%gO!#6822h!t&:1Q!sT7i!tX=!s/$!t7%!s^5jg00Qa!uq>O6S2k!v?1Q2`fHfGO;!v&%S2S2l!vgNIfHg00TCS2mfGO1g00U]S2n!s2&W5S2ofGO1Q2YfGO1O?Q2Q!|4$Cg00XMS2p!sD%!t$%!~L$!sG-YgS2q!sG%q!sG,!sD$Q2^!s?%!yi'O3O2O2!z0$[DS2rQ1>Q1>!uK%[^S2sQ1Ip,3RNGg00\fS2tp,2fxfL!}`$<!w811!w50!s83!s%$2L!w:%u!wE,v!w\9wQ1}O3S2xfJg00]gS2yO5Q!tN'0!tN4!#=Q-!x`+!t&:z!t&&{g00_:S2|fJfIfHO3Q2yO5O4!vl'=Q1{!t9&!#6=$FO1!sa&}!#4/%!#8s%O1S2~O3S30!sb827!s]%31!s]&yO1S32O3S33Q16Q15O1S34Q1zg00`YS35g00a9S36f0g00b@S37Q34!#5u,M!tX&Q!s?22;!s?12}!s/&31g00b`S38Q34!xg$!s$$S39!xl$c@S3:O3S3;!u4,2f1O2S3<Q1{fNf1O2O3!#G`$i201rpB1120!yU%i211RpB0121O2f0Q!~w%2hQ2iQ2jQ!|L7JfI!|L$Q!|GPLfKQ2mfJO1Q2n!s,%o!s,%YfJ!|80Q2p!s?%!|36Q2q!sB%!|-7J!|-7!twTMfLQ2mfK!tw%!s,$o!s,%YfK!tw4K!tw>K!tw;K!tw5Q!}x-Q!}s-!|F+PQ2xfNQ!|Z22{Q2|fNfMfL!{j0!{4%33!yV$!y/'!x~%R!x~/!xy/!xt/!vOOOfNQ2mfM!vO%!s,$o!s,%YfM!vO4N!vO>N!vO;N!vO5g00c`!zjDPfOf5!#;>&deS3=!sY/fP!sR'fOO8!sK%f0S3>Q1I!sB%fO!vn$g00g:S3?fOO1!s5%hQS3@!sM'p!sM,iZS3A!tY+fP!uX$g00jaS3B!sz%g00keS3C!us%3BfPg00lmS3D!#F5%2`O3!#I@$n:S3E!u}$A!sw&0O1g00nSS3FQ1@O1S3GO3O1S3HQ!sP'!xP$1Q!s?%!~U'21x!xZ$!xX$!s$,!tP$!v21Q!v2+P!v2$Q!v,%!s=$fP!yu&?fP!v$$Q!u{%Q!sV&!sC%!uv-Q!u[+!sf$Q!ul-QQ!ug3Q!u;/S!u;4!u65!|CDUQ2xfS!|C9SfR!tm%!|CGW!|CF!vf2S!vf+R!vf/T!vf$S!vf+S!vf/T!sV$S!vf5T!vU+T!vf3T!vfAV!vfH!tl'U!tl$T!tl+T!tl/U!tl$T!tl5U!t[+U!tl3U!tlAW!tlD!xRDYQ2xfW!xR9WfV!tk%!xRG[!xRG!vD$W!vD$V!vD+W!vD/X!vD$W!vD5X!v3+X!vD3X!vDAZ!vDF!tW$X!tW/Y!tW$X!tW5Y!tF+Y!tW3Y!tWA[!tWB!wsD]Q2xf[!ws9[fZ!ti%!wsG_!wsG?fZ!v//\!v/$[!v/5\!uv+\!v/3\!v/A^!v/D!tK']!tK$\!tK5]!t:+]!tK3]!tKA_!tK@!wRDaQ2xf_!wR9_f^!tg%!wRGc!wRG!u{$_!u{$^!u{5`!uj+`!u{3`!u{Ab!u{B!t61a!s}+a!t63a!t6Ac!t6>!w1DeQ2xfc!w19cfb!te%!w1Gg!w1G!uf-c!uU+d!uf3d!ufAf!uf@!sh$e!sy3e!syAg!sy<!v_DiQ2xfg!v_9gfffe!v_Kk!v_GBfg!uQ3h!uQAj!uQ>!sf$i!sfAk!sf:!v7DmQ2xfk!v79kfjfi!v7Ko!v7Ik!u>An!u>:fN!#JrPnfmQ2mflO1Q2n!s,%o!s,%Yfl!#Jr%g00o5S3IQ1Ifng0108S3J!tj&1LQ13O1Q1VQ1WO1g011@S3KQ1CQ2mfmO1O2g012RS3L!s:/O7!v>$!sy+3dS3M!sy'cQ1XQ!sj&n!sV%Q!se&n!se94jS3N!se7o!se1o!se-g0160S3O!sj$!#WL'!vE&1SQ2Y!sS$6!sQ%7;S3P!sQ$!sH$!sD'4!sD%8DS3Q!sA23!sA%9`S3R!wWNofn!sh'<g01;5S3S!sL$!vZ&!uz&!uB&!sQ'5O!#;P'!~CFrQ2xfp!{29pfofn!{2Kt!{2G!wl$pQ!yI;!wq'mfo!wq/!s5&!xX/qQ!y:;p!y:1p!s`6!y5:!s`0o!s`0!y0$q!y09p!y0&Q!y'%q!xh+p!y'&Q3Q!s<2!#57$!xyOrfq!sc'<Q!xt-!~r$!u\$!u%&!sL'!xt2!ut'r!vV<q!vV1q!vV3r!vV<!s`0o!s`0!vV$r!vV9q!vV1r!v@+q!vV-!s<1!vVUsfr!sc'!vV0q!vV%!s,$!u%$!sL'5!|JNvQ2xft!|J9tfsfr!|JKx!|JLt!x-<s!x-1s!x-3u!x-<t!x-1t!x-3u!x-9t!x-1u!wp+t!x--!s<1!x-Uvfu!sc'!x-0t!x-%!s,$!u%$!sL'5!{\7v!ur<u!ur1u!ur3v!ur9u!ur1v!u\+u!ur-!s<1!urUwfv!sc'!ur0u!ur%!s,$!u%$!sL'5!zxLzQ2xfx!zx9xfwfv!zxK|!zxLx!wJ<w!wJ1w!wJ3y!wJ9x!wJ1y!w4+x!wJ-!s<1!wJUzfy!sc'!wJ0x!wJ%!s,$o!s,%!sL%5!z<0!u6$z!u69y!u61z!tx+y!u6-!s<1!u6U{fz!sc'!u60y!u6%!s,$o!s,%!sL%5!yXJ~Q2xf|!yX9|f{fz!yXJp+01A!y[G!vi$|!vi9{!vi1}!vS+|!vi-!s<1!viU~f}!sc'!vi0|!vi%!s,$o!s,%!sL%5!xw-!tf$~!tP+}!tf-!s<1!tfTp+01@f~!sf'!ti0}!ti%!s,$o!s,%!sL%5!xRGp+01CQ2!s-$A!xX8!s@$!tO&!x^NE!x^GPQ1I!t-%!v=&!t6$!vV,p+01B!sB/A!v\[C!sq$!sl-!vb/!s:&Q2n!s0+o!s0+!sX+5!xW+!tf$C!tf/B!tf[D!sq$!sl-!tf3B!tf+B!tf+B!tf+B!tf%!xTGG!xT&E!xT<!t_-!xWNI!xWG!vP$E!vP/D!vP[Gp+01F!sl&E!vP6E!vP+E!vP+E!vP+E!vP'!tHUH!ve&!sn$F!tH6F!tH+F!tH+F!tH+FO1O5!wpGK!wp&I!wp<I!t],!wpNM!wpG!v2RJ!tw&!uX$H!v2$2Qg01<GS3T!sG$O1Q2Q!s{&!s6+Q3Ag01=^S3U!t2A!t$&IO1O8!v:$!sj%!#\+%!s3$Q!$I/%p,1KO2S3V!s/$!#Y82p+01L!#cY@!x;1J!x;+J!x;+J!x;+J!x;KO!x;&M!x;<!v5$L!uS$!x;NQ!x;C!s@%f0Q!wN%L!wN2M!wN'Q!wIJL!wI'N!se%!wI-MQ!w;>O!#gnB!tb,N!tbSM!tb'O!se%!tb-N!tb?P!#eZ>!xu1N!xu+N!xu+N!xu+N!xuKS!xu&Q!xu<Q!tg$!uC$!xuNU!xuK!w+,P!w+SP!w+'R!tv$!w+/Q!w+?S!#i`B!tPLQ!tP'S!tU$!tP/R!tP?T!#gd<!xT1R!xT+R!xT+R!xT+R!xTKW!xT&U!xT<U!te$!uA$!xTNY!~KM!vrLS!vr'!ta%!vr/U!vr?W!#kXAp+01V!sg?X!#kY:!wY1V!wY+V!wY+V!wY+V!wYK[!wY&Y!wY<!sv$X!uQ$!wYN]!wYM!v1$X!v1?[!v1IY!v1+Y!v1+Y!v1+YO1O5g01?0!#=YB!$^W'ra!#=f/,2HHO<!vk$QQ2Tp,!#<H%O2S3W!s7$2sp!$Lj,jO1S3XO2S3YO2O2S3Z!sb+Q2Sp,1SO2S3[!$NK$p,!$TG%!$Jj4!s+'2;O1S3\O1S3]!$E933^O2S3_Q3YO2S3`O2S3a!t='RQ2S!#h?'O!$Od&!#hP'2]Q1c!$:{,2S3bO2Q!u+'c!u+/!#_b'!sm,!#_s&!s[0d!s[1N!s[3N!tJ1q!tJ-e!sm-f!sm1!#ra%O2S3g!sp'!#ru,2S3h!uw&iO2S3j!sd0!$G`'2S3k!sd&!$Yi/2Q1uO1S3lO1S3mO2S3n!st&oO2S3p!st/g01@KS3!#iJ$!sz%r!t`'!s;'Q1Jg01AQS3sg01B1S3tQ1Cg01BQS3uQ2Y!uk'!se$vO1S3wQ2X!s?/S3xO2S3yO2S3z!t[&{O2S3|!tX/ClS3}!tX+Q2R!tU$!s8'!#\T$g01E1S3~!t+040O2S41O2S4!w:+43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:!#4|%ZQ4:!#3lF`!#3l%^!#3l;^p+01]p+01\!#3lMb!#I%F!ts%QQ3aQ49!t|Gd!t|&b!t|<bp+01a!uP$!t|Nf!t|G!ts%QQ3cQ48!t|Gh!t|&f!t|<fp+01e!uP$!t|Nj!t|G!ts%QQ3dQ47!t|Gl!t|&j!t|<jp+01i!uP$!t|Nn!t|G!ts%QQ3fQ46!t|F20!t|&n!t|<np+01m!uP$!t|M22!t|G!ts%QQ3jQ4!#=bF24!t|%22!t|;22p+021!uP$!t|N6!t|G!ts%QQ3pQ44!t|G8!t|&6!t|<6p+025!uP$!t|N:!t|G!ts%QQ3|Q43!t|G<!t|&:!t|<:p+029!uP$!t|N>!t|G|Q43g01FJ!#@He!#;Q$E!#<x%Ep,1KO2O2g01G^!t,j!sO'O2S4;Q2T!s6'Q1L!$nh$4<O2S4=!tD$I6!tD^A!tD'g01JLQ3V!uM$!#Bf21Q3\O1S4>O1S4?O2S4@O2S4A!tN$K_!tNcR!ve+g01M5!uEdg01NQS4B!#G8&2S4CQ2QQ4Bp,1Sg01ObS4DO2S4E!s=%!#CP+3bO2S4F!s='!#Bx-S4G!s='!#BZ&3eO2S4H!s='!#B#/4I!s=&!#AX&g01PfS4JO2S4K!sV$!#@u'3yO2S4LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4R!#>p$4CQ4R!|~GE!|~&C!|~<Cp+02Bp+02A!|~NG!|~F!ts&QQ4EQ4Q!t|GI!t|&G!t|<Gp+02F!uP$!t|NK!t|G!ts%QQ4FQ4P!t|GM!t|&K!t|<Kp+02J!uP$!t|NO!t|G!ts%QQ4GQ4O!t|GQ!t|&O!t|<Op+02N!uP$!t|NS!t|G!ts%QQ4HQ4N!t|GU!t|&S!t|<Sp+02R!uP$!t|N!$ZgF!ts&QQ4IQ4M!t|GY!t|&W!t|<Wp+02V!uP$!t|N!$W9F!ts&QQ4KQ4L!t|G]!t|&[!t|<[p+02Z!uP$!t|N!$TBF!ts%1}g01QnS4Sp-0p-0Q1CQ38g01RJS4TO1g01S6S4UQ!s3'VS4VQ1Cf1O2S4Wg01T4S4XQ1C!sE$TRS4Yg01U6S4Z!s;'UaS4[g01V@S4\Q4\g01V`S4]g01W@S4^Q!sQ&Q4[Q!sG$Q!sB%dS4_!sB:XHS4`!sB7f3O6S4ag01XlS4b!se:YPS4c!#PQ$Z;S4d!s1&^S4eQ1CQ13O2S4fg01[AS4g!v2$^O2S4hO3S4ig01[dS4jQ!sA%1lO2S4kO4g01\KS4lO7O7Q!u19Q!u+:4O6S4mQ!u#9Q!tz$Q4iQ4jg01\kS4n!s7$!tM%cO2S4oQ10Q4>O1O3S4pO4Q4lO7S4q!tZ$3FQ4\O1Q4qO8g01]N!t4,]O2S4rg01^0f0f2g01^bS4sQ35g01_<S4tO2S4uQ1z!s9&\f0f2O2Q4tO3dg01`HQ1CQ2Sf1O3O4S4vi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zX$6i274__p!s4%7i284__p!zt%8!z_+g01`gS4wQ2Qf1!#WI$f0!wh&x!wU$O2Q2Qf2Q2TQ4xQ!#AS$y!s=%!sT$1!sT&z!sB$!|5-6!s+$7!s+$8f0!sU$!%;$~11!sk:;!#^K14{!#^^2!s$SS4|!#`/$Q3[p,1SfGO4i297__arith!wT$9i2:;liafast_de!wx%:Q2TQ3_!vI$Q1}Q!#310!~w$Q!#3#%Q4WQ!~k&Q4Y!{29!~M8!|=<a!{zBd!s+$f!{r&3mO2S4}O3S4~Q4jQ4k!{p&!}G>!}+C!so%!|a+50!|a050O8Q4rQ4v!{V%!{J%!{A%!{9%!{1%!{%2Q!z|4mO2S51!z|351!z|%52!z|1!sT$3!z|F4!$5s+O2Q3k!s4+f4O!tu%9!xS-n!xS8!xV5g01aAS54!u@$VQ1Cf2O2S55f!s@$_S56!vm$O4S57!y#rm!y#Ig01b=S58!s4$!#7{$!%FO%2S59!yE&2_O2S5:O3O3S5;!yGK!#7h85O6S5<!tkA!t2&!yb,=!yb1=!ybCi2;4__x!#5g$;!yp9!ys+!yE'0Q2]f1!uc$O2S5>!yz-3!yz$>!xd$!yw02]f2!sX&!y{9;!z%8!#iE+Q3g!$~f+!s>+f9O5!z34h!t0%+02\Q!%NvBp+02`!$~_%1b`S5?p+02aO!$~J$1d7S5@Q1I!s;$p,1SQ4D!#Af$!s=,!#Pj/!sB4M!sB>!#Pt,!sB4!#Py,!sB3!#kX'4J!sB%!wk%2T!#Q#+f!zU$A!wE&!%2R$5BQ3zO2S5C!#oU$!|q%Dg01eDS5E!t,&ff4f3O4!wf%S5F!wo+000i2<4len'!wk$<i2=2P!s2%=!vL%fPS5G!tu,!#rY$Q1EO2S5H!s6$!w:$O2S5I!u0$g01g`S5J!w:,!uB-}!uB0K!yp$BQ4!u+$LQ!th1!t`%!tZ/i<S5M!wf53!vj$M!w'5!s?1!#Tg-3!#r|%4!tV$N!sK&b!#mT,41!#GA&!{\%!s$7!#I4Fe!#I4%c!#I4;c!tI$!vM%!#I4L!$mqF!{_%c!wK%!z'+d!{Z9d!{Z>d!{Z>d!{Z>d!{Z>d!{Z;5AQ5CQ5DQ!z~+i!z~1O!y<>Q!zk+dQ5HQ!zR&Q!zM%d!zM/5KQ5LQ!ssBM!v853!s?0!z+9d!z+3!yy+e!yyT!vQ-e!x$9e!x$>e!x$>e!x$>e!x$>e!x$Mj!x$1P!x$He!x$5e!x$6P!x$Ee!x$;e!x$;e!x$<f!x$P!~yGi!~y&g!~y<g!tG$!uw%!~yM!$v3F!x;+g!yj9h!yj>h!yj>h!yj>h!yj>h!yjMm!yj1Q!yjHh!yj5h!yj6Q!yjEh!yj;h!yj;h!yj<i!yjR!vO-i!wg>i!wg>i!wg>i!wg>i!wgMn!wg1R!wgHi!wg5i!wg6R!wgEi!wg;i!wg;i!wg<j!wgN!~QGm!~Q&k!~Q<k!tE$!uu%!~QMo!~QOk!yQ>l!yQ>l!yQ>l!yQ>l!yQL31!yQ1S!yQHl!yQ5l!yQ6S!yQEl!yQ;l!yQ;l!yQ<m!yQP!vM-m!wI>m!wI>m!wI>m!wIM2!wI1T!wIHm!wI5m!wI6T!wIEm!wI;m!wI;m!wI<n!wIL!}rF31!}r&o!}r<o!tC$!us%!}rL33!}rOo!y3=30!y3=30!y3=30!y3M5!y31U!y3G30!y3430!y36U!y3D30!y3:!uU2!s?1!y3931!y3N!vK-1!w'>1!w'>1!w'M6!w'1V!w'H1!w'51!w'6V!w'E1!w';1!w';1!w'<2!w'J!}6G5!}6%33!}6;33!tA$!uq%!}6M7!}6N33!xm>4!xm>4!xmM9!xm1W!xmH4!xm54!xm6W!xmE4!xm;4!xm;4!xm<5!xmL!vI-5!ve>5!veM:!ve1X!veH5!ve55!ve6X!veE5!ve;5!ve;5!ve<6!veH!|RG9!|R&7!|R<7!t?$!uo%!|RM;!|RO7!xO>8!xOM=!xO1Y!xOH8!xO58!xO6Y!xOE8!xO;8!xO;8!xO<9!xOJ!vG-9!vGM>!vG1Z!vGH9!vG59!vG6Z!vGE9!vG;9!vG;9!vG<:!vGF!{nG=!{n&;!{n<;!t=$!um%!{nM?!{nO;!x1MA!x11[!x1H<!x15<!x16[!x1E<!x1;<!x1;<!x1<=!x1Fg01jPS5\!$DC]HQ1W!%IS'1}Q4Sg01kgS5]g01lRS5^!sG-O!&0P$S!%J4&O2S5_g01ljS5`g01mOS5a!vQ$^Q3sQ2Rg01mnS5bQ1WQ2SQ4sQ1CQ2SO2S5c!tD,!%K%%!sD%!t%-dO<!$%K3!#{T%!#{O+!#z_?g!t>,eg01nPS5!$$m&!t6-g!#y:%!#x~:Q5_f0!#vi$O4i2>7!$'\%!s9$>!vT%Q5]Q5^!uJ,VQ1^O1S5h!vR%!uZ'2CO2S5iQ5`Q!vH1Q5b!v/45dQ5hQ2C!vV'!sb$j!v3c5gQ!u{+!sy%k!uvDi!uv,!uk%O@g01o7S5lg020>S5mg020ZS5n!|C%O2S5oQ1Wg021:!$iA$1S!z:'!zZ-O6S5pg022MS5q!|~&2SQ2SO4S5rO4S5sQ5mQ5o!v;+5pQ!s?%tO2Q!{af[!x-1WQ1[!{M+4<O2S5u!wt:!{9$5cQ1[Q4<!wj&!sX%v!wjde!wj,!sy%w!wjDu!wj3!uO1[Q!zJ'4<!xf&x!uO:!uF$5v!z;&!z0fwQ5fQ!y}Fx!u93S5yO@Q5lQ!xu,[!xp,z!xpi\!xp4\!#5?/nO1S5{O2S5|!xxC\Q5{!xx&!sX%}!xxo!sy%~!veD|!xxA\!xx+5{!xx%60!uO:!uF$5}!xxm~!xxI60!xx461!xx3\!xx+62!xxf!#6{&[!#7w8[!#7o0!}L$63!#7oK!|c'!#7dh!~mE63!xs4!|Z+tQ!|Ih!u['\!vO9\!vO1!z{$64!vOM!z:&!vOj!|DD64!vO4!z1+tQ!yxh[!vJ4[!vE+4<!v@&5!#7;A!v6lw!v6J5!v6=z!v6$p+03@!&MOOp+03Dp+03Cp+03B!$e=%!&AZC!s],!&A`Tp+03!tF%!%'U$3CO!%'U%!s0%o!s0+Y!s0&!&<P0!sE+!#@F%!&<S1!sE+q!sE,!sB&^!sB+!&A{4!#N@DH!#N@%F!#N@;F!uQ,!#N@MJ!#N@E!wXI!tN%!wXYHp+03G!wX&!%HO'3!%HO'3!%HO'3F!wX7F!wXAF!wX>FO!&FUep+03I!u?$!u:&G!u:+G!u:+G!u:+G!u:7G!u:AG!u:>!&Qq5!yjGL!yj&J!yj<J!uO,!yjNN!yjG!v|RK!tw&!v|$I!v|+I!v|+I!v|+I!v|'3I!#U0%K!#T>+1!%tv9!t,$O!%ty-!s8+!%kb,!ss&!%lG8!si4n!si>!%e88!si4o!si3O!si+!#X[&!vR&1S!uu&J!%_I/!sR$!sI$!sE-!x2%Q!sB8!z7$!%POQ3L!ta%!sl,!%S[13!%NF'3!%NF'3!%NF'!sX$!%u]3!|&/K!|&AK!|&>K!|&YP!|&&N!|&<Np+03M!ut$!|&N!&P-C!s@%f0!yD,M!z|IL!z|4L!z96N!z|?M!z|4M!si9!z|=M!z|4M!z|6N!z|<M!z|4N!z`/M!z|1!sB4!z|XO!ta%!sl,!z|3M!z|+M!z|+M!z|+MO!%}[:!t'$!w7?N!w74N!w76O!w7?N!w74N!w76O!w7<N!w74O!vs/N!w71!sB4!w7XP!ta%!sl,!w73!%T^'3!%T^'3!%T^'!sX$5!#33<O!#33@O!#33=O!#33XT!#33%R!#33;Rp+0!v`%P!#33MV!#33TQ!z,?P!z,4P!z,6R!z,?Q!z,4Q!z,6R!z,<Q!z,4R!yi/Q!z,1!sB4!z,XS!ta%!sl,!z,3Q!z,+Q!z,+Q!z,+QO!&$;8!t%$!vJ?R!vJ4R!vJ6S!vJ<R!vJ4S!v-/R!vJ1!sB4!vJXT!ta%!sl,!vJ3!%Y['3!%Y['3!%Y['!sX$5!}O;S!}OAS!}O>S!}OYX!}O&V!}O<Vp+03U!up$!}ONZ!}OUU!y@?T!y@4T!y@6V!y@<U!y@4V!x|/U!y@1!sB4!y@XW!vw&!sl+!y@3U!y@+U!y@+U!y@+UO!&&a6!t#$!u]<V!u]4W!uA/V!u]1!sB4!u]XX!ta%!sl,!u]3!%]y'3!%]y'3!%]y'!sX$5!{u9W!{uAW!{u>W!{uY\!{u&Z!{u<Zp+03!u/$X!{uN^!{uM!xS'Y!xS<X!xS4Z!x7/Y!xS1!sB4!xSX[!v4&!sl+!xS3!%`C'3!%`C'3!%`C'!sX$!&+r2!s}%!tk-Z!u/1!sB4!u/X\!sq$!sl-!u/3Z!u/+Z!u/+Z!u/+ZO!&%H,!zZ/[!zZA[!zZ>[!zZY!%Ys%3!%Ys;3!t+$]!ul$!zZNb!zZM!w}']!wa/\!w}1^!sB/]!w}[_!u`&!sl+!w}3]!w}+]!w}+]!w}+]O!&-G23_!tf/^!tf[`!sq$!sl-!tf3^!tf+^!tf+^!tf+^O!&&u'!yc/_!ycA_!yc>_!ycY!%^Z%3!%^Z;3bp+03a!uj$!ycNf!ycM!w\$a!w\/`!w\[c!uA&!sl$a!w\6a!w\+a!w\+a!w\+aO!&/SZ3d!tM$!sn&b!tH6b!tH+b!tH+b!tH+b!%r>$!x|1c!x|Ac!x|>c!x|Y!%bZ%3!%bZ;3fp+03e!uh$!x|Nj!x|M!w>R!t^%!vd&d!w>6e!w>+e!w>+e!w>+e!w>1!#[l-f!#E@$b!w?/!#P1-!sF%!wf8!#F/-!sM&q!sM2g022mS66Q!%l0$!sO&1Q40!so/1JQ3sQ3t!s{$u!sO/O2O1S67!%mu%!s<'S68O2!%#,%!%[b&!s9$2TQ3wQ67O!#N['!#4'4g!z,Ag!z,>g!z,Y!%gc%3!%gc;3jp+03ip+03!%gcM3n!z,L!xe5h!xeBi!xeIi!xe9Q!x`/i!x`Ki!x`,9!x`,!s<$S6:!x`5:!x`,9!x`9!uH/j!uHIj!uHFj!uHKj!uH,;!uH,!s<$S6<!uH5<!uH,;!{$=k!{$Ak!{$>k!{$X4!%mg%3!%mg;3!w%$!yp$!%mgM42!{$Y!t;$l!x>Im!x>Fm!x>Km!x>,=!x>,!s<$S6>!x>5>!x>,=!z^>!tw$n!twFn!twKn!tw,?!tw,!s<$S6@!tw5@!tw,?!z5;o!z5Ao!z5>o!z5Y!%rx%4!%rx;42p+041!za$!z5N6!z5Yo!t6%!wmD41!wmJ!sO%!wm%A!wm+!s<%S6B!wm5B!wm,A!wm2!tN/2!tNK2!tN,C!tN,!s<$S6D!tN5D!tN,C!y;843!y;@!sE%!y;9!sB%!y;U!%w7%4!%w7;46p+045p+04!%w7M4:!y;O!wD/4!wDK5!wD,E!wD,!s<$S6F!wD5F!wD,E!wD3!t/86!t/,G!t/,!s<$S6H!t/5H!t/,G!xK77!xKA7!xK>7!xKY!%z^%4!%z^;4:p+049p+04!%z^M4>!~`R!v}88!v}'!vz,!s9&!vw2!sE+9!sE&!w'%!sx5!sF&!s&$2!sf6:!sfB:!sf,!x&3;!x&A;!x&>;!x&Y@!x&&>!x&<>p+04=p+04<!x&NB!x&L!v\2<!v\B=!v\=>!v\A>!v\>>!v\5!vs$Q!'z39!vY$O5!u#$!t6$H!#\t$4AQ!'t+/qO1S6IO1O2S6J!'st$Q1_!&=t38O1S6KO2S6L!'l'$6M!%iC$6N!#Oy%!t-:!s%$2FO!#:+%O!t8%PQ1^Q6L!sa:3mO2S6Q!t\/p!&Cg%2u!sg%R!tT&S!tT&T!tTF1h!tR%U!wg%S6VQ1^p,1S!sbDS!u5%O2S6W!sZ$!&'i%!s^=!u^&X!u:,29!u%&Y!u%&Z!vWG!z'$S6[!tM'\!v34!w\%]!t'&^!t'&_!t'C!&G''2S6`!wT$]!sY@!y:$!sT$aQ1^Q2J!u4G!'mP+2S6b!s^$D!t4A!+%$$6cO2S6d!ub'!zG'2>O2S6e!tHGG!tH'S6fO2S6g!vV,6e!vJ&h!vJ&i!'}0&!st53l!sj%jO2S6k!sj$!t[&!$0i0!s$/!tk0BQ!|d%!|54BQ!{k:BQ!{`%!{94BQ!zo;BQ!zU?BQ!zE%!z/4BQ!ye%!yC4BQ!y%:BQ!xl:BQ!xM:BQ!x5%!w|4BQ!wZ%!wD1BQ!w+I!#9/FF!#9/%D!#9/;Dp+04C!tF$!#9/MH!$DuE!uG+D!xn;E!xn;E!xn;E!xn<E!xn@E!xn;E!xn;E!xn;E!xn;E!xn;E!xn;E!xn8E!xnL!sq-F!vi;F!vi;F!vi<F!vi@F!vi;F!vi;F!vi;F!vi;F!vi;F!vi;F!vi8F!viH!|WGJ!|W&H!|W<Hp+04G!tD$!|WNL!|WOH!xS;I!xS;I!xS<I!xS@I!xS;I!xS;I!xS;I!xS;I!xS;I!xS;I!xS8I!xSJ!so-J!vN;J!vN<J!vN@J!vN;J!vN;J!vN;J!vN;J!vN;J!vN;J!vN8J!vNF!{yGN!{y&L!{y<Lp+04K!tB$!{yNP!{yOL!x8;M!x8<M!x8@M!x8;M!x8;M!x8;M!x8;M!x8;M!x8;M!x88M!x8H!sm-N!v3<N!v3@N!v3;N!v3;N!v3;N!v3;N!v3;N!v3;N!v38N!v3D!{CGR!{C&P!{C<Pp+04O!t@$!{CNT!{COP!wu<Q!wu@Q!wu;Q!wu;Q!wu;Q!wu;Q!wu;Q!wu;Q!wu8Q!wuF!sk-R!uo@R!uo;R!uo;R!uo;R!uo;R!uo;R!uo;R!uo8R!uoB!zdGV!zd&T!zd<Tp+04S!t>$!zdNX!zdOT!wY@U!wY;U!wY;U!wY;U!wY;U!wY;U!wY;U!wY8U!wYD!si-V!uO;V!uO;V!uO;V!uO;V!uO;V!uO;V!uO8V!uO@!z$GZ!z$&X!z$<Xp+04W!t<$!z$N\!z$OX!w9;Y!w9;Y!w9;Y!w9;Y!w9;Y!w9;Y!w98Y!w9B!sg-Z!u4;Z!u4;Z!u4;Z!u4;Z!u4;Z!u48Z!u4>!yEG^!yE&\!yE<\p+04[!t:$!yEN`!yEO\!vv;]!vv;]!vv;]!vv;]!vv;]!vv8]!vv@!se-^!tq;^!tq;^!tq;^!tq;^!tq8^!tq<!xgGb!xg&`!xg<`p+04_!t8$!xgNd!xgO`!v[;a!v[;a!v[;a!v[;a!v[8a!v[>!sc-b!tV;b!tV;b!tV;b!tV8b!tV:!x1Gf!x1&d!x1<dp+04c!t6$!x1Nh!x1Od!v@;e!v@;e!v@;e!v@8e!v@<!sa-f!t;;f!t;;f!t;8f!t;8!wSGj!wS&h!wS<hp+04g!t4$!wSNl!wSOh!u};i!u};i!u}8i!u}:!s_-j!sx;j!sx8j!sx6!vuGn!vu&l!vu<lp+04k!t2$!vuM50!vuOl!ub;m!ub8m!ub8!s]-n!s]8n!s]4!v?F52!v?%50!v?;50p+04o!t0$!v?N4!v?N50!uG751!uG4g024;p,2dsp,3HWFO!$'w&!%&r&!#~s+2S6lQ2R!s8,!&}|&xO2S6m!tX$!tH$!%@zQ54p+053!vY$!%@zM!s]&!%<HW55!sg$!$Jd$5!u]$n!s0+o!s0+Y!s0&!%:435!$8o@5!$8o=5!$8o5!}/H5!$8q%5!$8q;56!uQ,!ynN!'1&F!wXI!tN%!wXY8p+057!wX&6!wX+6!wX+6!wX+6!wX76!wXA6!wX>6!wX9!u:U9!u?$!u:&7!u:+7!u:+7!u:+7!u:7!$:8@5!$:8=5!$:8X5!$:8%5!$:8;5:!uO,!yjN!'5pF!v|S;!tw&!v|$9!v|+9!v|+9!v|+9!v|7:!v|A:!v|>:!v|5f1!u7T=!w8&!u7$;!u7+;!u7+;!u7+;!%C325=!%;5G5<O1O!%;5/!s8%!%/205=!%/u=!si1n!si>!$~7;!si1o!si3O!si+!#9~&!vR&!$v'&!sT$!$v'/5=!$hA,!sE$!zC%Q!sB8!xJ$!$b{Q5>!ta%!sl,!$b{15<!wx+<!wx+<!wx+<!#[aU5A!}5&?!}5<?!ti,!}5NC!}5F!x8+?!ypI>!yp4>!y,6@!yp??!yp4?!si9!yp=?!yp4?!yp6@!yp<?!yp4@!yT/?!yp1!sB4!ypXA!ta%!sl,!yp3?!yp+?!yp+?!yp+?!#^@6!vL+A!w7?@!w74@!w76A!w7?@!w74@!w76A!w7<@!w74!+%G-5!+%G0!sB5!w7XB!ta%!sl,!w73@!w7+@!w7+@!w7+@!#`CS5!'A$%5!'A$;5C!tg,!~#NG!~#OC!xy?B!xy4B!xy6D!xy?C!xy4C!xy6D!xy<C!xy4D!x]/C!xy1!sB4!xyX!s'$D!sl-!xy3!%co'5!%co'5!%co'!sX$5!}0:E!vJ?D!vJ4D!vJ6E!vJ<D!vJ4!+,8-!sE$!vJ-!sB4!vJXF!ta%!sl,!vJ3D!vJ+D!vJ+D!vJ+D!#cwQ5!'HG%5!'HG;5G!te,!|CNK!|COG!x4?F!x44F!x46H!x4<G!x44H!wp/G!x41!sB4!x4X!ta&!sl,!x43!%e['5!%e['5!%e['!sX$!#eP/!u]+I!u]<H!u]4I!uA/H!u]1!sB4!u]XJ!ta%!sl,!u]3H!u]+H!u]+H!u]+H!#fWO5!'N4%5!'N4;5K!tc,!ziN!'N4F!wG+!%cc;5!%cc35L!w'/K!wG1!sB4!wGXM!sq$!sl-!wG3K!wG+K!wG+K!wG+K!#g^0!u/+M!tk/L!u/1!sB4!u/XN!sq$!sl-!u/3L!u/+L!u/+L!u/+L!#hRM5!'R^%5!'R^;5O!ta,!yNN!'R^F!vq+!%]4-5!%]P05P!sB/O!vq[!sq%!sl-!vq3O!vq+O!vq+O!vq+O!#iF-!tf%Q!tf/P!tf[R!sq$!sl-!tf3P!tf+P!tf+P!tf+P!#j4K5!'V9%5!'V9;5S!t_,!xWN!,1zG!vP$S!vP/!%X7Z5Up+05T!sl&S!vP6S!vP+S!vP+S!vP+S!#jz+!tHSV!ve&!sn$T!tH6T!tH+T!tH+T!tH+T!#keJ!'Y,%5!'Y,;5W!t],!wpN!,1@G!v2RX!tw&!uX$!%Sl$2Q!+@C$5!,0E$!sv&!s6+!+5;L5W!+5;%5!s4$!,2G'!s3$!+1G=5Z!+DXM!td%n!s0+o!s0+!tC&!w{J!'\+%5!'\+;5[!ti$!uE$!w{N!'\+C!s@%f!+DX%5Z!w;2[!w;SZ!w;'\!se%!w;-[!w;?]!+DXK5\!tbS[!tb']!se%!tb-\!tb?^!+DXK!tb%n!s0+o!s0+Y!s0&!xuIa!xu&_!xu<_!tg$!uC$!xuNc!xuK!w+,^!w+S^!w+'`!tv$!w+/_!w+?a!+DXj5_!tP'a!tU$!tP/`!tP?b!+DXI5`!xT+`!xT+`!xT+`!xTK!'EC%5!'EC;5c!te$!uA$!xTNg!~KM!vrLa!vr'!ta%!vr/c!vr?e!+DXD5d!sg?f!+AMG5d!wY+d!wY+d!wY+d!wYK!'={%5!'={;5g!tc$!uQ$!wYNk!wYM!v1$f!v1?i!v1Ig!v1+g!v1+g!v1+gO!$%L$5!+'6_!&Ea3\Q1^O!&O|&!${z$n!&O|A1^Q6K!&RM%!sX%oO!&P/g!&RM$!sy%p!&EwCn!&]33>Q3B!v5%g026aS6!&\I&!&PH&g027>p!&],>!&Pg%rO3g028JS6!&b{$CQ6rO3!xK%2!$,]$!#RP%g028gS6tQ1<f0O2S6u!vl%6uQ3nO2O2S6vf4f1f2f1f!yZ$i2?2Hx!y^$?!s+$2Q1=Q6v!yI0l!yI1!sQ$1122g029Q!z_$!xh++05jp+05G!$/w-kQ2DQ1^Q2U!sF$!yR&:!{s$l!sa/kp+05H!sa/lQ2?Q1^Q!+FE/\!sR$O1O2!so$<!ts$m!so/lp+05I!so/mQ1yQ1^!sl+!s`$=[!sD&n!#V3;mO1p+04aO7!sr,nQ6eQ1Z!%34'5!%Ib$5g02>h!sJ&o!sx<n!sx%b!sx/oQ29!u]'q!sW$O1!%3|45!%Hy'!up&@4!sf%60!t<<o!t<%c!t<-60Q1!$@J$a!sK,!u6&AAQ1K!wo%60!sa$5oO2S6wQ2SO2g02AcS6x!y1$CQ!s<%3g02BFS6y!s6&2O2Q6y!sm,1!sm$60O2!sD$Q35Q!sh+!sK+2!sK%1!sK%!+9fF6!$1`%6!$1`635Q1Bf2g02BcS6zQ!s%1!s\&:g02CeS6{!w@&!wCA6!%Ba'O2S6|p+064O2O2O3Q2@Q!sk0!zg0!s^$2S6}!sX00Q1aO1S6~!s`,!wT'!t7%S70!sW26eO1S71!sW$Z!vX$X!sW12!sW0E!t$'!w%'5!w%%!sG&S7!u--!{{+2S74O3Q73n010!s#$20101!#:HJ6!$5<D1!xh33!te%2!xh&S75g02DbS76g02ECS77g02FKS78!z|&5g02GQS79p+067g02HUS7:!wq$7Q1C!{b$!s0$Q1Q!s9'!#9|$!s='!|9&!sC&+063!s@'!xpA4!%5<%7;O1S7<O2S7=!s`-!xe14!sQ%>!sG&!ws+!sk$S7?!s>'a!s>1@!s>'U!s;&!s6&!t++38Q1CO1O3S7A!,s7&!s$/g02I2S7B!s0$J9S7Cg02K<S7DO4S7EO3S7Fg02L@S7Gg02MHS7!&_-$!s%m5hO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cQ28Q1^Q!uW+!s=%dO1S7!|[$fO4S7gQ37Q77Q7GQ7HQ!so%hQ2>!s`,!sS%iO1S7jO4S7k!sX%g02NPS7lg02OXS7m!se$!tQ$nQ1!'~f11Q!-7^$!%:N%7oO3S7pQ7mQ7hQ1xQ1rO3S7qO2S7r!t^'lQ!sH&!u>%!sH$sO2S7t!u$-!t9%^g02P^S7ug02QfS7vQ7uQ7cg02RnS7wQ1!vt$xO2S7yQ1dO2S7zQ7w!-6M$7{O2S7|O4S7}!tJ-mQ7zQ1l!u>$1Q!-;8%7~O3S80Q!ty$81!sU,80Q!tk$82!tk-!sf%!$/M%7wQ2SO1O4S83!v_+T6S84Q4tg02U>!sI'!sQ/5!ub1r!w\$yO4S86!tz-s!t_&7!sT-c!v8%!xl-iO1S88O1S89O1S8:O4S8;!t-06f!sX$uQ!v`'!tY$>O1S8<O2S8=!v[%8>Q!vS$8?O4S8@!vS08>Q1lQ!vF%A!v2&B!vF-A!ty&C!tG,!sY%!vF6D!tk1j!tk$cO4S8E!v51v!u,'h!xD$xO1O2S8FO4S8G!sP&84Q3:g02V0S8H!w07I!t;1cQ1^Q8=O4S8J!vt02>Q1ZQ7HQ!vi%KO4S8L!yN1v!tZ'xO2S8M!vS&N!v7,O!v7&P!v7-O!v7&Q!v7-N!v7:R!uK'!y5/h!x_0!xR%SO1S8TO4S8U!u~/Q8HQ8T!}g$dO1S8VO4S8W!u;38F!u0&X!u0,Y!tt&Z!u0-Y!uD&[!u0-X!u0:\!u04!vQ1!y~%]!tG&^!tG,_!tG&`!tG-_!tG&a!tG-^!tG:b!vQ:x!vQ-!vL$cO1S8dO4S8eQ38Q77O1O3S8fO3S8gO3S8hO3S8iO3S8jO3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8rO3S8sO3S8tO3S8uO3S8vO3S8wO3S8xO3S8yO3S8zO3S8{O3S8|O3S8}O3S8~O3S90O3S91O3S92O3S93O3S94O3S95O3S96O3S97O3S98O3S99g02VbS9:!#>o&!#H'%7=Q7=f5g02X0S9;Q1CQ7=Q1C!#FL&|f0O3i2@1zpB012@S9<!#QU%!#N4$!#Pc37!'1xI!+3Z&59O3S9=g02XNS9>Q9=!#PfA!tV$!+2O$;S9?!tV&!#Aw%Jf0f1O2S9@Q9@O3pB!+&j+S9Af0!#@O5!%`s+9!+QT,O2!#Qq$!s+$:S9Cg02Y5S9D!v=$!-@{$]Q6KQ3s!'2o$9EO2S9FO2S9GO2S9Hg02YUS9IQ7=Q9GQ5]!#QN%2SQ7=O2S9JQ2R!sC%O2S9KO2S9LQ2QQ!s?+!t5/6!sF$MO2S9NO2S9OO2S9Pg02Z8S9!sZ$9K!s+$Og02Za!s1$JQ4sp-0Q9JO2O3Q5`!vJ&2RQ1Cf0!#R9%!s4$Q1Cg02[GS9RQ2R!#Rg%1i2A1y!sM$A!sS%S9S!yH%!#V[%7=O2Q9GQ9Ng02[eS9T!wU'!s%/b!t=/!s1:b!sS&!s~$g02\KS9U!tg+\nS9VQ1b!tg&4O2i2B1m!sc$Bi2C1n!s1$CQ1cQ1c!'9g&cO2Q9FQ9MQ!tf82]!tfE!sJ$!tf+Q!ta'Q9VQ2]!t\,!tW%!tR&!wt$Q6oQ9EQ6Kg02]RS9W!#ZN%!s%%3s!yN$!tA85a!t;&3sf0!zG%!wA%!$|4$KQ6oO<S9YOBOBO<O6S9Zg02^7S9[Q7;O1S9\!y}'<O2S9]Q9[Q3vO1S9^!s?&3wO2S9_g02^\S9`!-Kx'9a!%a%&DO2S9b!s4&!sB%c!sB'I!#_B&!s+%S9dQ9`!%[+'9e!sN'9O2S9fQ!s_+6Y!s_3gg02_MS9h!w~$dO2S9iQ!'1V%cO2S9j!tP'dO!'1o'!t3$k!so1l!sN'!s\$mQ4Sg02`5S9n!t$%f1O3pB0000i2D2Ha!vq$DS9oQ!sS$Q9c!#N\,DS9pQ!tb%3XO2S9qQ!tW+3X!tW+3!uE4r!st'!tD$3X!tD,!t>'s!sH&!ss&!sh/!sF$t!tF&4?O2S9u!tF,4?!tF+!+8x/!tF$v!tF04?!tF5w!tF0!+9b1DS9x!tF&2>O2S9y!tF,2>!tF+2[!tF3z!tF02>!tF5{!tF0!sh0!sF$|Q9`Q!%cY&9}!y?'RO2!yM-S!tF3~!t|&1xO2S:0!t|,1x!t|+6m!s\2:1!t|01x!t|4:2!t|0!sh0!sF$3!vD'cO2S:4!vD-c!vD,d!tF35!vD1c!tF56!vD1d!tF37!tF'VO2S:8!tF-V!tF,W!tF39!tF1V!tF5:!tF1W!tF3;!tF&9MO2S:<!tF,9M!tF+9N!tF3=!tF09M!tF5>!tF0!sh0!sF$?!y+$!%c3%:@!wV'!s4$A!y/-h!tI3B!s_$!%kn%:C!sN'L!ye0M!s\3DQ9`Q1a!s\&E!yb'aO2S:F!s_,1f!s_3G!t=$!%hO%:H!t/']!t=0^!s\3IQ9`!-Zh':J!wD'?O2S:K!s_,2!vw4L!+EU$!+EX+!s%D37Q4Tg02`YS:Mg02aES:N!#<@$anS:OQ1CQ7OO2S:PQ!s?$Q!s:&NO2S:Q!s:01\O2S:R!s4'WO2S:SO3S:TO3S:UO3g02bWS:!zb$W!tI%Q:M!s~1QO2S:X!s~1]O2S:YQ!ss%ZO3Q!si%[!si'!s/+W!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!#R#$!#gd6!s$~!s$~!s$Y!#Tw+4Q1C!s+6!+\x$9O2S:\f=!$#'&O4f=!sG0:O2S:]!sG/O4f2!sp'!s:%f5!sY0<O2S:^f7!sY/S:_O4f!t\2!sd&4!sd0;O2S:`!t?23!sY26!sY0=O2S:af8!t?1bO4O4!+_6C!'U1A4j!+^O%2!uL$c!+\{&:d!+m>+!t$\59!su+e!su`:c!su2f!tlf!+a?%4O2S:!'eW&S:h!t$`!#[t$59Q:gO3Q9>!s7&:c!t<&3\O2O3S:i!t>+j!t>D^!tU[!uW&RO2S:kQ!+d+/gO2S:lQ5:O3S:mO3S:n!v1-NO2S:o!#]u'!t8E:oQ4}O3S:pQ4jQ:!+de+S:q!uV~!uV%!~A$rQ4hO3S:s!tO$!u2I!t|&r!t|-t!t|w!tc&k!tcIn!tc4u!va|g02cCS:v!vl-hO2S:w!s4'tO2S:xO3S:yQ!s-%z!w#Uy!uB-{!w#xz!w#U!tc/|!tc~r!tcIs!tc4}!#47`!'si$PO2S:~Q5fQ:x!#3y&;0!t$D_!t?U!#6R%f!t4+!#jvJ:iO3!sa$!,$T$oQ10Q1jO1O3S;2!st+3O7S;4!u/}!{8+S;5!+r3:?O6S;6O7S;7!tW~!yG'S;8!tW;@O6S;9O7S;:!#:Le!~I&nO2S;;!s4'!/:S%2S;<!we%:m!tf+=!#<ke;;!su+>!vkz5fQ;<!t4+?!vk;AO6S;@!,/>-!x&\!#rq'S;A!sVA9=Q5f!{Y-<O3S;B!~\,;CO8!s$E!#t$Fi2E4__x3!s4$Ei2F4__x4!s4$Fi2G4__x!sV%Gi2H4__x!s^%Hi2I4__x!+yG$Ii2J4__x8!s4$Ji2K4__x9!s4$Ki2L5__x1!#^u$Li2M!s5$!,1+$Mi2N!s5$!#m4$Ni2O!s5$!t^%O!s+$!+zS%i2P4__p!s@%P!#\2S2TQ2Sf;O2S;D!s3&2O2S;EQ2Tf=f3O2!s<&6O2S;F!#w/+5f7O2Q1Jf?f@O2S;GO3Q4wQ!+v|$>Q2]f:!+~Z$;HO2S;If?O!+{a&?!&L7$;Jf>O2O2!s]/3^O2S;Kf@!sS+@!sS&L!sS3?!sS&M!sS02]f<!tF&NO2S;Of?!s]0Q1Kf?f>O2S;P!s,%QfB!sf+B!t;&RQ;P!s]4@f?O2S;S!s,%T!s]02]f>!+~\&;UQ;S!sd4A!vE%V!s,%W!tC1!u?$XQ;V!s]$2RQ1PfAO2S;Y!#yL'f<O2S;Z!sZ&<Q1JfGfH!sV$!,e9$!sP,GO2S;[fJ!s:/FO2S;\fL!tD+CfAO2Q2]fD!u-+]!sR&DO2S;^!sb$RQ2SfCO2S;_fP!sv-!u-$!s?%`!u$%;`Q!/<;$S;a!#c_-!s+~!s+'!,&-0E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!,&p%!s+$Pf0Q2Tp+06N!$?F%O!%'A$`Q3oQ3xQ3w!$AS,!$?W%!$QT-K!%W=,!$@t$OO!&]h+!&O>%;b!t0%!$$M4O!$$M';c!$$M+fIfJp!,Q_&Cp!,Op%3>p+03?p+03@p+03Ap+03Bp!'qf%4Ap+04Fp+04Jp+04^p+06:p+06;p+06>OR!$%I$i2Q8__sat22!,,>$Qi2R!s8'6!s8$Ri2S!s8'7!s8$Si2T!s8'8!s8$Ti2U!s8'!$&E$Ui2V!s8&3!$UP$Vi2W!s8'1!s8$Wi2X!s8'!$'%$Xi2Y!s8'!#7U$Yi2Z!s8'!#7a$Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8&4!u&%`i2a!s8'!u&%ai2b!s8'!u&%bi2c!s8'!u&%ci2d!s8'!u&%di2e!s8'!u&%ei2f!s8'!u&%fi2g!s8'!u&%gi2h!s8'!u&%hi2i5cstr!tm%ii2j4cstr!s4$jO4O3O6O8Q2rQ4U!//J$;dQ;dQ!%Ps%?Q;dO1S;eg02cfS;f!$2_%6!/Ju$g02dfS;gQ!$JY$8Q!$JTa4!s@&6|!s/'}!s/&72!s/'0Q!$IE-5O1Q!$I+8Q7BO3Q7CQ7DO4S;hQ7cO2S;iQ28O2O1Q1^O4g02ejS;jQ;df0O2S;k!%SG&g02fLS;lf0O1Q;gQ;hQ7fO2O3O2i2k2bspB012kO2S;meQ!$M`+Q7EQ7gO4S;neQ76Q77Q7FQ7kQ98Q!$6=-?Q1^Q7>Q7>f8Q!$68%>!v3$!$68$}f0O!#=K$@S;o!$63%9?Q9Af0!#3/%6!#3Y,O!$3w0;pQ9DQ7>!$2|$;qQ9I!s4%!,>v-!#>HA!#dJ%!#qz'!#s'1IO2S;r!#r'0YO2S;s!s:1!$;}$O2S;t!#rD$;uO3S;v!wi$:VO2S;w!t:4!#s''R!ss1XO2S;x!sn&yO3S;z!sl+{!sl&!s/,w!s/4!sJ~!sJ&!#uJ2PO2S;|!s:'!#vS07MO2S;}!s:&!vk25hO2S;~Q!vH%S<0!{<&!uc$<1!tX<!tO+!t#+!t;&LO2S<2Q!so%!sm&3!u+:KO2S<4!tJ$!sP&5!t?<!sA+!sJH3!sna3!t:O!t^j!yU~!yU4!sJP!w|21[O2S<6Q;y!w|+7!sP&!s/+!sk>!zG,~!s}1^O2S<8!s}$O3S<9!t++:!t+':!t+<!sJH!tt=!wJ+!#45:1ZO2S<;!tk$S<<!ti+=!s^<<2Q<9!{i->!t9'!yq4!u25!yq5!sJ?!sw+!t1+=!sn<!wL,!#32'PQ;z!tv-?!st4!u#~!u#'!tC+!#3v'!w{F!xkQ!y7\!#wX~!#wX~!#wX~!#wX&!#uG%!#vp24!#uQ%6O2S<@O4S<AO4S<B!#va98!sU&5O2S<C!#vO-!#vE,8O2S<D!#vE-S<E!sa+7O2S<FO4S<GO4S<HO4S<I!,VmZ!#d$G!#qH$;;!#q=$<JO3S<KQ!#w8+LO2S<L!#gfG!sz%<L!#q=$<M!#eb/O7S<N!#q=|:w!#q2$<OQ4jQ!u#+S<P!sdA!tt%:w!tt-Q!ttw!tf%!v++!sSBK!tc4R!vY~v!s+$x!x`'FO2S<SO3S<TQ!s-%U!vr2V!vrG<T!u5-W!vrxU!vrT!tc0X!tc}!x&+!y+G!tc0Y!#iN_!}q&!,_u'<Z!suaM!su2[!suaO!su2\!su`!#sZ$<S!su+]!#l3v!+au%|O2S<^!wu0S<_!toBx!uf2`O7S<a!#qn|!}Z-b!#n%::O6S<cO!#sDZ;1!t#;;O6S<dO7S<e!uX}!|g+S<f!tW;<O6S<g!uXF!#5rD59Q!#t&&<J!tH+!$0mC:!ux[!#s$<=O6S<i!uK-!#qTF!#qRF!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!#p0-!#p$$i2l4__p!#qz$l!#XoG!#n%'0Q2]f3!#mm$<jO2f7!#je'7!#mH$<k!%8&$!sZ,7!#lD$<lf8!sS+8!sS&m!#Am$nO2S<o!sY,8!sY&pf2!sY+2Q2]f5!tI&qO2f8!#mp38!st%r!s,%sf:O2S<t!sf&:!tA&uQ<rO2O2S<v!sc09!#Cf$w!s,%xf4!tH+4Q2]f7!tH&yO2Q<w!tI4:f9O2S<z!s,%{f;!sd+;!uB&|Q<z!tF%}!s@&6Q2]f9!s~&~!,oB%!sB&>!t|%=0!,vp$=1Q2TQ;K!sI&RQ1Pf=O2S=!#nG&4|Q;P!sd$f?!,pO%!#oY+BO2S=3fC!s:%;ZfE!sD/CO2S=4fG!tJ%;GQ2]fA!td%=5O!#uL&!tT$6!#oq+!sz$7fK!#oq1A!s?%8O2S=9Q2RQ=8!#ot%!#oe~!#oe%!s+%!#okT!#oM/!s+$l!#oS'5!#eT%6O1O2S=:Q3`Q3iQ3!%<Q-!#oJ7!sc&!#cF3p+02ep!,_U&gp+02hp+02ip!,T>%!+[Z$Ip!+W+&hp!'k:%!'\-$5p+04Ep!%P2&bp+05eOM!#dC-!#i`+!#iX-;eQ!#iK2!#fm&hO2S=;Q2>!#gU'Q!#gF+Q!#gA0j!#gA$!#g;'=<!#g;3kO4S==!#g;-rQ97!#eg'!#3m;!#RP$!#Wo+!#dA&<6!#d6$=>!#Uz&=!#T]&!s/~!s/~!s/~!#V'i!#SsH!s+$<F!#Rq/=@f4Q<@O4!$KV-!s_&!#S\&<Ef5!$Jk-O4!#S/}!#M1$4O2S=AQ:mO3S=B!#BP/!#GoF=A!#?%&=CO7S=D!#O;|59!#Rn$=E!ttT!$Kh'O7S=F!tqw!tc%!v++!sSBB!tc4G!vV}!$Du%f!$DW$=H!s-&I!#H+0=J!x]HH!u&-K!vgxI!vgT!tc0L!tc}!$RF+=M!x|H!tf/!#[oC!$D,D!$=wD!$=J[;?Q<cO7S=O!sg,!z/f~O3S=P!#P~%7oO2O3S=QQ4j!~1-!$G7$xO2S=RO3S=S!xhH!sf3rO2S=TO3S=U!t,,!tI+1TO2S=VO3S=W!x2+XO7!#K#~!#K#%!#J\F6Q2]f4!#E1%Y!#J\+<kf6O2S=Z!#JU-2Q3^!#I\$!sI$mf2!#Ju03!#G~$=[!#Ju/2]f6!t/&\O2S=]f3!#Hz33f8O2S=^!s,%_f!+&}%<uQ=^!sS44f9O2S=`!s,%a!sS'1Jf:Q2]f8!t;&bO2S=cQ=`!sg45f:O2S=d!s,%ef6!sg+6!u8&fQ=d!$:M,;O2S=!-|,%!#Jv$Q2]f;!t7&hO2S=iQ;D!#HY+!sW$jfAO2S=k!#K\0!$N@$=l!zS$S=m!#KW$1xO!#Mn+;!yk$Q1JQ=l!yW$O2S=n!#H~c!#HTUf0Q=:!$8R7!$8I46!#H/%!#HK+!#G}Ch!#GZ2C!#GZ-!vV,;gQ7EQ7nO2S=o!vW&p!s?-!wH$q!~%&r!vf'Q=q!}T&s!s4$o!}C&tO2S=uO2!#GK3rO4!#GH-tQ96!#GHT!$$R$JO2S=v!#zr3!#Ge-!s/%;!sJ's!#y=$=wO3S=x!#C{'!#H&$y!t53<8Q!#HI,z!#EC&!s/+y!s84!s/by!sAX!s/~!s/@!#H@w!#tY-!#Gd6<F!#G_~!t5$L!#GT%{!#>S/!#:NJ}O3S=|!#B[/O7S=}!#@Fv!#hl$!tqJ!tc%!#qY-=~!tcZ!#tQB!vY%!t9/>0!t9Z!#BiC|!#Bi2>1!t9[J!uLG!t902!#Ed|!#qFO!tc03!#Ea~!#EaL!#EBa!#Dv728O2S>4O3!v:'=XO7S>5!#Co~!#CoM7Q=YO2f!+$R%53f7!#AM,<l!#fT/3mO2S>6!sI1pf9O2S>7!sL&9Q=\O2S>8!#fs/=_!#e{/3mO2!#CH0=a!#e^/=bO2S>9!#C'0=e!sJ'<|!#Bf&=gQ!#BA$!#B,'!#Ap&2!tN%!#AV~!#AVB!$Ry0!#AQ=!%w<-!#AVk!#A@/cO2S>:!zK&!w0+Q>:!#A@$><Q=tO2O2S>=!#A53tO4S>>!#A8-}Q95!$Io-1UQ1^Q1mQ1m!%zD$!$Ir$1m!s+$!$^|$m!$Ir,>?!%QF&!yh$@Q9DQ1m!$IN$>AQ9I!s4%g02gIS>BQ1a!%UC$>C!&#V&CQ6K!%rf$>DO1S>!s<'1aQ1J!%Uv%1_!s_,FO2!t3$!s6'G!%t,+S>Hg02gjS>I!sF,J!%GZ&!s4$K!#jW+>G!#It$>G!sB$!ys'S>Lg02hQS>M!sk,NQ2R!tv&2S>O!#I}%6K!sk&TQ>G!%{O%!sk'Pg02i8S>Q!sk,RQ>D!uS&>F!ui$!sS'Sg02i^S>T!sS,U!sS-GQ1a!sS,VQ>F!s='C!$MG1Q!#3+:1!#FH=RO2S>W!s:'!$LJ&<6g02jDS>X!$P}$jmS>YQ!&/G%!#gA$>Z!#A|%:VO2S>[!t-:!vR$\!s:%g02kVS>]!s1%l?!s-&`!$n8&>^Q:XO3S>_!$?N+!#H1'>ZO3S>`!tC0a!tC&!s/,[!s/4!sJ~!sJ~!sJh!wR+!wG'Q!vx+;r!vo&b!vm-c!s^F!$HW&<4!wa,!#Kz'!sy%d!#H1,!t#%e!u==!sA+c!sJ=c!sJ~!sJV!v=>!$SK'!vF,2!vF6!s8&!$W4&;x!s/'tQ!|e'!s$1!vf&f!tY'!vok!snGf!snF!x'~!x'X!v>b!#3^~!#3^~!#3^{!$L>~!$L>~!$L>pS>g!%Ds>!#V3%:!s6&:\f:!%C9/2Q<A!%Cy;3Q<CO4S>h!sf+!#Vy%D!sl/!sC,!s]&7Q:]!#W=$O4S>i!#WBCY!#L}T!%&7$!&FS'S>!%?g,!%2U\!%,K$iO2S>!%7+&S>l!saA>k!tX0O7O8S>m!#RgC!s=8g02m>S>n!u7U6pQ9>Q5e!tT'6S>o!tR,!#o'EkQ=VO3S>p!%Cu+!$P#$6pQ4fO3Q>kO3S>q!t/'8S>r!#UDv!#\c'<JO3S>!%?ZN!u@+4}O3S>t!#\c2>u!#\c|!tqJ!tc%!#[P/v!#\cy!vY&!t9/w!uvxU!uvT!$L]->x!uv[V!uvG!t90y!t9C!$N:a!tA%!$Id+>z!suat!su2!%ELC!$MeD!$M8D!$Kd~!y<+S>|Q!$HoG!t99<fQ<iO7S>!%E4a!#37$gQ59!$IX2>!#g2C!%SiE!%>/[!$&Y+?0!$J,:>O6S?1O7S?!#eL,!#;A\!$5;$fQ4kO3S?!#b/&S?4!sdA?3Q5fQ!%>2-?!#b\7!s$/S?6!#bosK!s+$L!#b{%B!$Km+!#W/J!#Y~,f:O2S?7Q2Rf:!#Z#0?8Q>Dg02mbS?9!s:':!%<r+:Q1T!#|3$2]Q6Kf2O2S?;f;O2S?<!#X~'?=!#dQ+9Q<qO2S?>!$#e+f9O2S??O2S?@!sO/3^O2S?A!$J20mO2S?Bf9O!t9$!#eR,:!sV&D!tL%E!sY+<yO2S?Ff:!sY%G!#eB&{f=!t#+=!t#&H!$K3&?I!$#7/;!vA%J!s,%K!s`0<~O2S?LQ?J!s`%M!s`0<!t]%N!s,%O!tB1!u#$PQ?N!s`%!&aM$Jf?Q=hO2S?R!$LH-A!tq&S!s;/@!sj&T!$L]$?U!$&&%!vk$V!$LR,!/gh$fA!$LR%S?W!xl,EO2S?X!$L7$QQ;^fI!tC,!%@i$]fB!%=:&?YQ=3Q2QQ=7fMO!%<~1!+`E$?!1S|%?Z!$L1~!$L1,S?!-M94!%=#^!%<m8<!$L@%=!%<m+f2!%<iR=!#hs$<f3f7f8p+02lp+02mp!-nW&op+030p+031p!,n$&Pp!,g2&op+040p+048p!+L9%5hp+05ip+05lOOS?\!#i4-!s+$0i2m1q!s1$mi2n2H!#4+$ni2o2H!%24$oi2p2H!%9D$pi2q2H!%7s$qi2r1H!s1$r!$M4SnO2S?]!$0&$!$M4B|!$M41?^!#jX3}O4S?_!#jX,81Q94g02n?S?`!wO-m!%8f$^Q1aQ1y!+na'rO2S?a!$P,'^!&DU+!&DR2!/Qv-!$dmVf!#9W/=VO3S?b!#9W'c!#9WAbQ5fQ4!-5u&O!&E>AQ1C!}:%f0Q1Jf0!$0M$?dO2S?e!}<$dQ51!}<&126f!1S1/?f!yD/S?g!v3I!utORO3S?h!ut+i!uEF!uB,xO2S?jO2S?k!u5'p,1SO1!u,1l!u,f!u#+TO3S?m!u;$!%l]&!u&G!u$&!y|$nQ4x!w7,!u$7oO<!$683zO2S?pQ7~O2S?qQ!$5z&!$5o$?p!#6[%!t/$s!$5o481!$5o/82Q93Q!{~1!s21aQ29Q1!+yD-!t%$t!|0+JQ!x~v>4O3S?u!x~+v!x~O28O2S?wO2S?!1Lm$6Q!{$3y!u$e!xk&~!xkO?n!|t$!tc:z!x\+?qQ!#y$&><Q?rO2!x862O4eS?{!x;-3Q92g02oZS?|!#xw+!x<0p+02j!$;P/!uv?!#I7O;1Q4aO7S?!#KD+;1!/^0HS?~!t\&!#?U'0O2S@!&Rd$@1!s:&!s3$2!#=U37S@3f0!$ak/+0!-br$!v}-@4!xb&!'##`!-RN$}!xdB!#zi%3mO2!&~|&!s+$>S@5!z9I!wA95!$0b,!|]@!/bh$!%k;,6UO1O3S@6!#9$&8!zpE5!z@$53!0+|+!sl$2S@7O!wM0!#8},p+03I!%I|1@8Q?gO:!#>SMzO2!/\i$!'pY'!#>U>!&^H%2O3S@9!#>]+!|@43O4eS@:!|@-5Q91Q5c!s|'!#6`$!su'S@;Q@;O3eS@<!sq35!sq$=!sq-6Q90!$'#/!1~5%!}'%5n!$'#&!&SF$!$%p%!$'#+!#4?ebQ9>Q!#?%'!xME!tS%?dQ?dO3!#4B7!$'F%9GO2Q9I!s1%!z}_!#3@=!{4E!%s6+@>O7S@?!#U6e!#BO+@@!#BOF!#U$,!|OG2QQ@0!|R$1!0KE$@AO2S@B!#L~/!2/y%@CO2S@DQ2RQ@C!#M%2!|r44!z^$E!ws/!#HHL?]Q1r!#H=Ey!#H=0!|^46!{k$F!{k-7Q8~!&e/K!#eCl!$^h$!%4_I!yd%!$df-@!$df,!tLV!#>H$!$\aI!$\H$!#@i+@H!yaE!s+$!#3D$!#Wq&4zf0!#>_$51f1O2O2S@!#W3+f!#C,%@JQ1Jf2!$W902!$W9&f1!#Aa$@KO2S@LO!#<H4;!#Em$!z7/2fO3S@!$ug/!tE&><!#Ec->;O2S@N!yL67!#EX0;Q8}!#66/aQ1^Q7@Q7@f4!%]$&@Q!#4^'70!#63n4fQ9>!yP/!wN?S@O!tV+f!tU&1!s>$Pf0!''u+!,M0$@Q!#ID0Q9DQ7@!#6J'!s1$!#6J~!#6J:f!#4v/S@RO7S@S!{g+@S!#5/MRf0Q2dO2S@T!#['$@2Q2Rf1!%pq&@U!#4p1@Qp+05`!#>^0!#V1Mi!#U~G8:!#4gA;O4eS@V!zD-@Q8|!zD/!+I3&Q6ift!zD&6i!zD,6i!$AR,@W!'E<&iO2S@XQ9DQ6i!$AR$@YQ9I!s4%Q>BQ6e!$>5$@ZQ!$A7'6e!$A7/!sI+[!$A7$!s6+\!$A7,@]Q>I!sA,^!#f#-Q@!-f3%@\!#e~0@_Q>M!s[,`Q!$@o-!s[%TQ@\!$@o0@aQ>Q!s[,b!$@=+@[!$@j-@cQ>T!sN,d!sN-\Q6e!sN,eQ@[!s=&1!$@eQ!$'Z,!$%vD!$#TZQ!#~aS!$PD%>O2S@fO3S@gQ9>Q!#~S-@!#o|+!#lT~!#lTZ?8Q!#kv02>O2Q!#kb,@iQ!#dl~Q!#bn6!s+$m!s+$n!s+$o!s+$!03/$!#c/$r!#A&O6f!#3AE?!#bA1@j!#3D3@O4S@k!#:b-BQ8{!#Y<>6eQ29Q!#Y'/!#b5~!#b5,!zN%l!#8<'!0/9A@l!#b5`!{j%nO2S@oQ2RQ@n!#b5/!#XA2@pQ?yQ!#XG,!#]}'8!so$q!#]}$@r!#X]-1JQ@q!#]}$@s!#Xh7BO4eS@t!wg-CQ8zQ!#f}86eQ1yQ!#fq/@pQ?lQ!#_d,@r!#@i-@sO2S@!$n458C!#@i0DQ8yQ!#Z%96e!#Z%$@4Q@5Q@8Q@p!#S$N8>!#S$;!#Ra?D!v9$v!ts-EQ8x!#;@/!+]7/!s/+fs!#Qw&!s@+!#Q}'!sI'!#Bv2@OQ@P!#Pa6!si'!#Pg'!s7,!#AI^!#Oy,!#@UH@BQ!#@10Q!#Mi]6j!#3e?i!#?x?E!w^$w!w^-GQ8w!#G>/!2Tz$yQ1yp+05m!wU'y!wO-y!#VNohQ9>Q!#k['!#VNKjQ?j!#G@&!#iM6!xp$y!xj,y!#G/~!#G/=i!#VS1xO7S@y!#VSf!#o-'@z!w%D!#VS]4x!#VS%{O2S@|!#VS2xO2S@}O2S@~Q2RQ@}!#VS7p,1Sp+04E!#HbZ?]Q1v!#<GEF!#HbAGO4eSA0!{h-IQ8vQ!#_a4I!sO$1!sO-JQ8u!#4q/!+nY%Q6efx!#I3&e!za,6e!|6o@lQ9>Q!#<R'!|6K@nQ@n!#_^=6e!|1+!s1$!#5oi!{=]!#?++A2!#?+F!{=R!#^T32>O2SA3O2SA4Q2RQA3!{#6!#7W_c!zuF=!zuBJ!zL$5!zL-LQ8t!zL0eQ1ZQ7?Q7?f6!#Ww&?!xw,72!#<#8f0!&Au+!#VQ$A6!#VQ5?!'Bf3ZO1SA7O2O2SA8!#Vl%?QA8!#N&'!y[Y;1!$=0Za!#W9F!&[$/:O1!$v|'SA9O7SA:!{%C;1QA9!%<<$!#szF!u~&@0!0L-%Rf1Q!2`B&QQ;EQ2Rf2!s8&!#Lh97!%W-,A6O2QA6!1&b&5c!'rL%!#X2V!%U@&Z!zW?K!zWBL!zW$;!zW-PQ8sQ?`!$-v'!#Ed,2D!#Kg+^!#Kgc!$-;Ii!#K+P!$-#'4x!$-#-!$%n5A<!#Ju;NO2SA=!#Ju$A>!#Ju1A=!#Ju$A?!#Ju7P!vp$@!vp-QQ8r!vp,!vw'2D!#Jp+!vk$^QA<!#Jp1A>!#Jp-A?O2SAA!tB6Q!#Jp0RQ8q!#Jp,!t@,p+03!/Lv&?~Q!#{W$`!#=s+3!v?1B!sQ&!#{Rf!#DOB!#{R&^!#{R3AC!#C~_q!#ZEIiQ4jQ!#{?O4yQ2TQ4zQ!#{/4!vq&3J!#Af0SADQA<!#O$ON!#O$XR!zD$E!#zc/8pQ!#z&/UQ8o!&Ht/!'|R+64O1!s0,f9!#:/%!sB,!#:6'!&K^'!#cp,AF!#:@2!%eU'!}92GQ9D!s|-9GO2SAHQ9I!s;0!#:1/!s%;!$hi$!$q@+]!s+$^Q<4O3SAIQ;u!$pC&AJ!sS&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#4,$!$m-D!s$~!%fW:>h!%fR2Df9!%fR,AKf9!%EH%!$n/'<Af9!sZ0:\!sZ1L!s5/O4O4SAM!#6pC!#6e>!%Yf'59O3SAN!$jW/SAO!#DkC!$iL[=A!$jr%:g!&;s$APO3SAQQ!%ew/=CO7SA!&7U~x!%g@$ASQ!%g@R!&|m'O7SAT!tqw!tc%!%cWI!vY%!tc0U!vV~!yO$<S!$s-&oO2SAVO3SAWQ!s-%X!voTAW!u2-Y!voxX!voT!tc0Z!tc}!x#+!y%G!tc0!&9<`!&8E$AV!~R+!&9<`!#o&%!y'%7O2SA]!$gx'AP!t3+^!t3`!#X%$A]!su+_!u&a!#R%4i!#R%/`!#SJY?0Q<dO7SA!$m]+@S!$g0:!#ySu7!#y;B!#hO$K!'t#$!%C,$Ab!$3W+8!%K:$9!$3L'9!$bG$Acf8O2SAdO2SAe!$dc&p!$f5,8!#Wo$f!$LI&Af:O2SA!%eY'!%KC$Ah!$f'%Ai!sk'xf<!t<+<!t<&j!&2<%SAk!$ew+<O2SAl!sP+=bO2SAm!$ez&An!tH'K!sw1^O2SAo!$eg&Ap!%K_+2Rf:Q2WO2SAqQ!%g/'!t5$rfD!#V_%ZQ2Rf<!$/P&As!#Vb1!s+_!#}0Z!%fb=!$bK=!%L@'!#J&'f2!%L>Sd!%LC$F!#Jc-!#Y&L=;!$26HT!#}s1At!#Mu3UO4SAu!#Sz-WQ8n!#Kn2!$?}T!#A7E!#^|9!#}IA59Q!$@J-SAvO7SAw!#RzIfQ9>!$un,Ax!#3FO!~t-Ab!1'k&!1#:$O2SAy!wK%f2f3O3SAz!ze@7f0!|7%!#Q+$2!yj75eO5SA{!y;/!xV'!#Z}$TO2!s1'VO2O3SA|!xP4W!#YI0ZQ8m!#Zb41y!#Zb3!#^O^i!wMA!#rf$!#^OSkQ2RQ?j!#^OE}!#\m1!#^O+XO2SA~!#^O$B0!$aE1A~!#^O$B1!#^O7Z!vh1[Q8l!#b>91y!#b>3A}!#`31B0!#_u-!tA:[!tA1\Q8k!#^N51y!#^N$ABQACQADQA}!#Z9OX!#Z9X\!tk15Q8j!#Z60`Q8i!#af5?!z&o!$1YI!z&R!$1E'!z&DB2!z&<^O2SB3!z&&4!z&2B3!z&&5!xg8`!vz1aQ8h!#iB:?!z&4B2!z&34!z&0!tA9a!tA1bQ8g!#eR6?!z&2B2!z&P^!z&Yb!z&4f!z&1!+<P'!$+s/!+]?/!s/+f7!#a=%!s@+!#CY'!sI+!#tR:!''@'!#tI3!ss+!#zf&!s7-!#<?'!''CP!%Rw'!%Rn-;uO3SB6O3SB7!#a@&B8!sa&!s/]!#[X8!#Z@1!%xW,>hf8Q<GO4O4SB9!#>NB!&iDD!&erD!%;^D!&bED!&apD!%:\f!#4Z9<cQ<`O7SB!'PxC!&]QD!%8i}?0!%;\0!#N8~!#N8,!$HYQ!#50$=ff7O2Q=ZO2SB;!#7%+1Kf6f5O2SB<f5!&6x-QB<O2O2SB=!sS07f6O2SB>!s,%?!sV+pQB>!sV%@!#Ly%3Q=\!&X,%SBAQ2TQ?B!s4&B!sY$|!s4&!+Ai$Pf:O2SBDQ2Qf?Q2Tf<!%2L&BE!$+0'f8O2SBF!'HJ$!t4$;f:O2Q;NO2SBGQ;ZQ2QQArfEO2Q!#MR~!#MRE!%1>2=:Q3iQ!1K'%VO2SB!,J~-!#M`G!&VL-f!#MS'!&V=@5!%s#2G!#76-!#MbPx!#MbEd!$#fAeO4eg030oSBI!#:2$O2SBJO6!s$ig031PSBK!tB/!+Q3%gQ99O3O4SBLeQBLg032WSBM!sB$!tr'6Q;hO3SBN!s[&8eQ!+Qz1!+R4+a!s/'`!sJ4!+Sy'[!s/'!+Tk&!+UI'!+Ut+!s\+!+Va'!+W6&!+WS'!+X<'!+Xg'!+Y2'!+Yd+!u_'!+Zb'!+[7'!+[T'!+\#'!+\s'!+]V'!+]s'!t^,!+^r%Q!+_G'!+_d+!+`D'!+aO'!+az'!+c1%Q7g!#?P&O3O3SBOO3!s$eSBPf0O4Q!xO+6Q;hQBPO4SBQeQBQg033eSBR!zZ$=!+m:%9!3]o&cQ1}O3O2SBSQ2!,s2,!sO322!sO+T!3sT,SBU!sX<5!sX+VQ26O3SBW!sR531O2SBXQ2:O3SBY!ss<=!ss+ZQ2@O3SB[!sR<B!sR+\Q20!{[$!tz%]!sY<C!sY+^Q2EO3SB_!sR<H!sR+`Q2KO3SBa!sR<M!sR+bQ2PO3SBcQ4SO2SBdO2SBeO2SBfO2SBgO2SBhO2SBiO2SBj!-,8$nQBRQBUQBj!$KP$BRQBWQB!%>\$!s4$YQBhp+05k!s4$[QBgp+05j!s4$]QBfp+05i!s4$_QBep+05h!s4$aQBdp+05g!s4$cQ4Sp+05fQ1}!%d#&!s$,!uT,BSQ20Q!'N|'9!'N|b5!s@'!+rR-9BO2!s>-!#G1&!#8H'!sD+A6!s/&@!t>&!#XS+!'OHGBkQ7nO2O!{]0!{E$Q;gQBkQ7h!sD4V!sD-{!sD4X!sD-!+i0'8O!{J$l!sT4Z!sT,8]!sD4\!sD-V!sD4^!sD-M!sD4`!tV08N!+jH$Bm!sO4b!sO1^!sO&!v4'4SO2!s$3SBoeQBoeg034@QBk!}~&7Q5nQ1Cg035HSBpO2SBqQ!0ea$BpQ1cQ7nO4Q37Q!s=/22Q7h!s=65Q7{!s=67QBl!s=6=Q8]!s=6BQ8V!s=6CQ8M!s=6HQBm!s=6MQB!u-$8QBq!$%+6SBrO3SBseSBtQBsQBRQ2QQ3[Q2R!{w$1!1soR!s%~!s%0!1t&HSBuO1SBv!sPE!s$?SBwO1SBxO2SByO2SBzQ2!2Qh-QO2SB{Q2RQ1QQ!sM%|O2SB}!sM&4;!vm$!#3S%5!za$~O2SC0!sG&3k!sc$!#3f&!si$C1O2SC2!t8/!~{%2SC3Q2R!s3$Q1LQ!uY$C4O2SC5O2SC6!tk1!,#u@7!uX$2SC7O1SC8O2SC9O2SC:Q2RQC9!xn&Bw!u}$C;O2SC<O2SC=!t34!#5>07!s|%>O2SC?!sr$>Q!se%@O2SCA!se0!$L+'!t\$SCBO2SCC!s\$B!uX$vO1SCDO2SCEO2SCF!sd1a!sd1GO2SCH!sd$G!tB&IO2SCJ!s\1U!tu-KQ2R!s8,Q!vk%LO2SCM!wh'gQ2R!u[,!wh%NO2SCO!#;W$CPO2SCQO2SCRO2SC!s:$TO2SCUO2SCVO2SCWO2SCXO2SCYQBRQ3[QBy!$Bi;H!$Bi0!$NRa!$N0<@xO7SCZ!#m]K!,?}'!uz%[!#mh&C\!$MeO2Qf1Q@{O2SC]!$Mj$!sv%^!#N_37f0!1~\%!v56O4SC_QBRQB}QCX!s/${QB|!#q}3!#\L&B6Q:VO2!#[;+SC`!$6J2!$5C$f!&v3;5O4SCaf2!$5m-SCb!#[OC!':{w!':p$!$6R'<S!$#j+CcQ4mO7SCd!xKI!$%Y$=!$&P'Ce!#s&Z!#UU$!|i$!2aQ$!1~2$Kf1f2O2SCgO2f3O2SCh!#3G&Kf2!&ck$Ci!$SL;!#sE+4Ap!2fT&p+03kp+03l!1wl1!|>{!|-C!$gR-O7SCj!wCI=PQ5fQ!|]+!|ZU2Tf0!2aS&C!#9F$Kf1!vs&l!|l$!|i9W!vf'4L!$Od1CmO4QBRQC0QCWQBRQ4;QB~!#4`14=!,Mw'+03m!#4d~!#4d,!wLF!0rz'!%u=-!#53D!0lx'!wIZ4<O!&ls$f!0rJ$!w;84;!vS>O4SCn!w>$2QCVQBRQ3kQC1!#8x2!%Q<04!#8}~!#8}->O7SC!%-w+!#8EWAO2SCpQ!#8;:k!uP?O4SCq!v<$6QCU!s/$3QC5!ugz!#6-A5f!%=i-a!'Cc-1!v6R!$2[%0!&Yg%@!yO9!$a|$8!#@;%9!#@M$r!s:$p+05h!}x3s!$S?D!#q01>X!s+$Y!td$_O2SCtQ;rO3QB6!#q&&Cu!s[&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!$SD~!$SDa!#Cn2!'fN$4O2SCvO4f8!sG&=@f8!':w2>h!sE+<E!+^_0O4!#4%Y<!$j:A:g!$Dp39O!$Dp,Cw!&1UD!$RDD!$PsD!$OXD!$MnD!$LSD!$K8D!$JcgA]!&Ac$!$JX/C!&;%C!$J'-!#MUJC4O!%,%'Cy!#yZ~!#yZ%!#8Q=2Qf8!$tu$!-lL$!$H]+7Q<j!#y;%<n!&lj-!$Ho%Ac!&l`+!&lV$?>!$HX%Cz!sT's!&/Z&?B!'S|&C{!$HL+!sC'F!$HB&C|Q<}QBD!tR&9!tM$;HO2Q!&24&C4!#JD3!s+S!#xNUf0Q6l!$FtR9!#x:$8fw!$F[4!1|l$!&&Q'3k!$F`,!&k}/!#HV%=QCT!s/$:QC<Q9[Q!#ZU$!,2#&!#Z^$~Q9^Q9_Q9aQ9dQ9eQ9gQ9iQ9lQ9oQ9pQ9qQ9rQ9sQ9tQ9uQ9vQ9wQ9xQ9yQ9zQ9{Q9|Q9}Q9~Q:0Q:1Q:2Q:3Q:4Q:5Q:6Q:7Q:8Q:9Q::Q:;Q:@Q:BQ:CQ:DQ:EQ:GQ:HQ:IQ:JQ!,&`,!z;?!s%+!#8t$:MQ:U!#?N$D0!s:&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#?N~!#?Nh!#>l$Df;!&Z#,;!$kJ+!s=-SD1!+x[5!+wu&:`f6!#?W0!#]P9!t'+]!t'/O4SD2!+xG3!'3_$SD3!#@OF!+wKD!'jlD!+vID!+qyD!+pED!+o&D!+m0D!+kmD!+jRD!+ir[;1Q!'mY/!sdR5Q?1!sd]8Q;6!sdE!'Nu~?Q;9!#Sj-A!#Am6!#Ay{!%^<-M!#B3%B!$<g,B!'pWK!s%+?7Q!+aP$<f3!#B<'?F!$av&Ajf;O2O2SD4!#Ae&|!&HA&?H!sB'5!sB&Ao!sB+Lf!$=B$D6!sz'O!+af&;J!&Ho&D7!$=_/=f<O2SD8f<O2!sS'?RQD!#CT$D9!sS0>f=O2SD:!s,%;!t'+MQD!&K_$D!30A$!+aJ$D=Q2QQ?7!'n0&;^!&Hm&=4!&Hm,@!sm$!'n+,AO2SD>!#Xk+AO2!&Ht$!%CC&@!sI%?!#D<c!#D`x!+^U4!'mz>O!#Zt%P!+^O-{!+^OUP!#EI$O!#x>5P!#x>$O1SD@!+^=,GfHp!+^8%!+^-;3Dp+04Bp!/w$&Kp!/K&%!+^-$<p+06?OO!#F5,Q!s+$!+^E$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!%f+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!%LW$i!s+$j!#^E;!#>q$:MQB7!#rx1!#=S8!#re+!#;w1!s6%Cv!'iI2!#<|'!#VN$3O2SDA!sV+!sf3<C!sf1SDB!#<qG!+$_Dj!#6sY!&]U97O6SDCQ;3!#j|J!+sr%!#RZ$;O2SDD!#R]&DE!#7Tc!#R=6;!'7_'Jf2f3!&#q$4f5O2O3Q2Qf!'?=&!s>$5f6O2SDF!+lm,RQ1Jf3f4O2!u#$!~rX7f0Q3r!+iN%!$$v'9O1O1SDG!}W6!0G9%SDHO1SDI!}Z,!3KH&21p+040O!|q%!#P-0AQCS!s/$?QC@!$Y01!#:-8!{e+;v!#N2%!%4Z&!s/]!$X^G!|]A6QCv!#FI=6QDAO4!,?E'!|I&@!#G/-f6Q<C!#_gH!$YX~!$YX,!$XJ[_!}:;8O6SDK!&kL\!+8p;9O6SDL!+8p^!+9V]<fQ<d!sdE!#Jr,!#D66!#D$c!#CbT!#^s'4!$~2$DMf5!#@j'5!%#?$DNf4!#_H/!'h'$3O2SDOf3O2!'g?0mO2QDO!sW45f4O2SDPf4!sW,=fQDP!#4g'P!tI%!$&Y&B>O2!%%a$QQ?7!#E5$QQ;Ff>!s0&D!+~3&2S!#`i&!#B@$9f:O2SDQ!#B@]!#AnH!#AP8!+05'4A!$Xj:!#_L&!$X[/i!#_D'!#_?'3lp+044p!&bL&H!#_N5!#62-!xP6!#621!'<M%Y!#uq,DR!#5_&!s/\!#6=A!+UdD!$gX~!$gX~!$gXX!$g9E!$fMZ;?!#480!#@6&O!#Pr|!3-x6!s%5B;QB=QB@QBAQBBQBCQBDQBEQ2TQDQQ=h!#Mr%j!,/;$RQ1Jf:f;O2SDS!#@Y<!~/s!$d%5f0QCrQ!$cmD!$$r%!~8GKp!1dm&M!~G0!#je$hOD!#A]5FQCR!s/$CQCEp+01k!$+la!%gZ-!#r^KD!#r^'!$30URf0!%gk'Rf1!st$!wf4!$+_-DGO2QDGp+05f!$/w3D!#ml$JQCQ!s/$HQCI!$3512R!$GO+!#F=%UQ2dO2QDUp+05c!$3F~!$3F-R!$75P!#K+'!$3mUT!v|+;!v|<Q2SQDU!u};O4SDV!vq$MQCP!s/$KQCL!$0cD1!%\|<=vO3SDW!%\|,DX!#95&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!#p6~!#p6U!%[aD!%@mD!$-S~!$-S~!$-SX!%QMD!%PxD!%OR,;1!#@q6!%OP~!%OP;AbQAeQAfQAiQAkQAnQ!%Li/QQ=jfCO2SDYQ;D!#@`a!#@fZ!%L=+Cr!$+GZ!$Bj+f5!$+QO!#@o$!&,m/!#LA$!#@t$OQ4SQBRQ3gQCN!$Is2i!#B2-48!$C}1DZ!#LwV<8Q!%5n+D!'ZZ&!s/]!#LwA!%5Q~!%5Q~!%5Qz!#LwD!%4hf!#32,C\!#32~!#32%!#M#`!#32$DYQ2Rf;!$Wj0!#3/~!#3/4!#LoQ!#3%2!#Lo[!#3'6O4!${,7O!${1%!$iY&g036PSD\!${3%:!${3b!$zL&C9!s/'!-mn&CB!s/'GQ!$zg-7!$zgID]Q7_O2SD!/&W%D^!xY$O!$oc/QD\QD]Q7`O2SD_!sO&_!sO>aO2SD!,YC%D`Q5{!sO;bO2SDa!sO&a!sx>dO2SD!5oe%Db!$CH$!sO8eO2SD!-E{%DcQC;!sO;iO2SD!-N'%Dd!sO=88O2SDe!sO&e!#Q3$!sO89O2SDf!sO&f!sx>SO2SDg!sO&g!uC=8cO2SD!2X7%Dh!v='!$|I6O2O2SDieQDieg037TQD]Q!$|H$5aQ1CO2SDjQ5q!-TJ%7!x+$4SDkQ37Q!s@0`!s@&l!s@4aQ5{O4SDm!s@4b!sZ&n!s@4dQC4O4SDo!s@4eQC;O4SDp!s@4i!s@&q!s@388QC!zs$r!s@49!sZ&s!s@4S!tP&t!s@4c!u+&uQ38QDjO1SDv!|@7O3SDwO2SDxeQDx!#=u$eQ4Seg038]!~B&;!~Bc7!s@'!$y+@!1>H'!%-h=8!sD-!#v7'!s_$!s;'a!s;7U!s8&!#3?FQDvO2SDyeSDzQDyQBRg039fSD{!%8Z%:!v6&<!v6c8!v67DI!uu>9!uu-D!#5m&DU!u]09!#5vJ|Q5qg03:nSD}Q35Q7sQ3:O4SD~O4SE0Q2QQ!uj-!sU$Q!sP&q!sP%E1O4SE2!sP?p!sP&3O4SE4!sP>80!sP&5O4SE6!sP?A!sP&7O4SE8!sP?O!sP&9O4SE:!sP?Y!sP&;O4SE<!sP?_!sP&=O4SE>!ur?!-{#&2>O3SE?Q4tO4SE@O4SEA!s^B!-}=$TO3SEB!s^&CO4SED!t>D1T!-|?$EE!s^&FO4SEG!tvE>!%&u%2!/'6$EHO3SEI!sk&JO4SEK!u'D!tK+L!s^&MO4SEN!%$[$EOO2SEPO2SEQO2SERO2SE!s?$TO2SEUO2SEVO2SEWO2SEXO2SEYO2QBRQ9fQ2TQ?t!&}D$EZ!#a~a!'C%,!$zYE!'-k+E[!#aeO!'C?&Q@KO2SE\!#DW37!$q#46O3SE]!#N5/E^!uebC!&x_I!'2#$!'&:+E_!uePCpQ2TQ@J!wk&`!ue9k!ue5a!#E]1!#>i'!%c+$D|!+D;$Eb!'1f$E!s3$dQ!#{>$Eb!'2-$!tC%eO2eg03<4SEf!s_$sO2eQ35p-0Q6s!zi&D~O3g03=9SEg!{2/6q!sG-SEhO4Q!sl%EhO2!/8E0eQE0eSEiQBRQE2QEYQBR!u''yO2SEj!zo$a!te&k!zom@z!zBS@~!wP9!%22'JO3SEl!wK/!z/c!#RZ+!yZS]Q!yO;[!t}0m!|11n!yM9hO2SEo!'8N/QEo!yG/pO2e!xT&7q!yB6E1O3Q!y=:E1O3SEq!y=,q!y=62e!y:$4QEX!y:-UO2SE!4fr&1QQ7o!t`+!$vZ3!%2i,!%2,f!%1-Q!+rI'EtO!%1-YCfQ!%0a+JQC!'4t%!%0_Smp+03n!%0_o!%/nKQ!#5q/!{:Q!4mF&Cl!xV,!{J9!%/[+N!#_b1Eu!{H9nO2SEv!vo&!{H'v!t6,O2SEw!{H+pO2SEx!{K53!{K>3O3SEy!{K,y!{K3SEzeQE4!{N%6QEW!{N-mO2SE{!{N'fQ7~!{N+|Q9[QDHO1SE!$h8&DIO2SE!$h8~!$h8WQ!#\?'!yw3!$?+/!$?2/!$^9&DAf3!$HH-!s4/!+kJ;!s6-5!#Yx$SF0!#{cC!s=:!~BE>!/Zc'!#3AA!srF!$y0/!6U3&O3SF1!t23;1O8SF2O8SF!+dzC!#~79>|Q5<!$>P^!$@796O6SF4O7SF5!t&+?4O8O8SF6!#cPS!#c29!~$'f2!}t'9cQ;E!~w%SF7!s/%!~R+f3O2SF8!+bs$QQF8!$=8&!sk%!&$L$!#6R0SF9!#bz?!#b\+!$Ul$!#b\-Q1ff3p+04Mp+04aO8!#4<,!$T/~!$T/R>CQ>HQ>JQ>LQ>NQ>PQ>RQ>SQ>UQ!+\/1@ZQ@]Q@^Q@_Q@`Q@aQ@bQ@cQ@dQ!'Br1>BQ2D!'CN$F:!'E~+2DQ!'E~-!sI+;!'E~$!s6+<!'E~,F=Q>I!sA,>!'E~/F<!#^=$F<!'E~0F?Q>M!s[,@!'E~/!s[%TQF<!'E~0FAQ>Q!s[,B!'EV+F;!'E~-FCQ>T!sN,D!sN-<Q2D!sN,EQF;!s=&!v2%6]!sZ&F!'I2,]!v20!sI+G!'I2%!s6'H!v2/IQ>I!sA,J!v21H!v2&H!v22KQ>M!s[,L!v21!1vq%FH!v22MQ>Q!s[,N!ub-G!v20OQ>T!sN,P!sN-HQ6]!sN,QQFG!s=&!y>&9!sZ&R!y>-9!y>1!sI'S!y>&!s6'T!v2/U!y>$!sA'V!v21!$38$QFT!v22W!y>$!s['X!v21T!v2&T!v22Y!y>$!s['Z!ub-S!v20[!y>$!sN'\!sN-TQ29!sN,]QFS!s=&!y>&R!sZ&^!y>-R!y>1!sI'_!y>&!s6'`!v2/a!y>$!sA'b!v21!#kI%F`!v22c!y>$!s['d!v21`!v2&`!v22e!y>$!s['f!ub-_!v20g!y>$!sN'h!sN-`Q6R!sN,iQF_!s=&!v2&L!sZ&j!v2-L!v21!sI'k!v2&!s6'l!v2/m!v2$!sA'n!v21l!v2&l!v22o!v2$!s['p!v21l!v2&l!v22q!v2$!s['r!ub-k!v20s!v2$!sN't!sN-lQ6L!sN,uQFk!s=&!|J&?!sZ&v!|J-?!|J1!sI'w!|J&!s6'x!v2/y!|J$!sA'z!v21!/8[%Fx!v22{!|J$!s['|!v21x!v2&x!v22}!|J$!s['~!ub-w!v2/G0!|J$!sN&G1!sN-xQ2?!sN,2QFw!s=&1!+oI`!+eR'AI!$PO+>ZO3SG!#fy$:VO2SG4!s^&!s/]!$&]8SG5!#G;'!+Z9[!+YdD>lQ<gO7O8SG6!#C|B!+VGD!+QpD!+OBf!+NmD!+N@~!+N@+!#G+:iQ<`!#GjD!$+Sf!+Jq-!%A'D!4bH'7~O2!%A3$!#by+G!,JT1SG!s'$9!s4':O!+J%~!+J%]?7f!$Il'SG;Q?=Q!%?x$!,ly$Ah!%?q%!%?n+!&b%%?D!%?n&G<!sP$m!+Ey$!,kC$?P!&:C$G=Q!$`6$<O2SG>Q2QfDQ2Tf!4\f$SG!-`++<!%@o$]f=!%SV$G!$`8+=O2SG!%or$R!s6&fH!s_+=!#Ts+!u=%!s+MSGB!s;7C!s;2!$/nT!+E-C72!#us$7!+|l$GDQBHQ2Rfc!#7I%Efc!$<WQ7!/wD$72fdfhfip!2_}&fp+03gp!,i}%!-Z#$Gp+04ep+04fp+06^p+06_p+06bOJSG!&ak/i2s2r!-Um$si2t2q!s2%ti2u3H!-Wf%ui2v3H!-X,%vi2w3H!-XL%wi2x3H!-Xk%xi2y3H!-Y2%yi2z2r!s?%zi2{2q!s2%{i2|3H!-Yi%|i2}3H!-Z0%}i2~3H!-ZO%~i303H!-Zn$30i313H!u$%31i322r!t3$32i332q!s2%3i343H!-[l$34i353H2!u$$35i363H2!u$$36i373H2!t[$37i383H!}]%38i392r!tg$39i3:2q!s2%:i3;3H!~0%3;i3<3H2!u$$3<i3=3H2!u$$3=i3>3H!'du$3>i3?3H1!u$%?i3@2r!sY%@i3A2q!s2%Ai3B3H1!u$%Bi3C3H1!u$%Ci3D3H1!u$%Di3E3H1!u$%Ei3F3H1!u$%Fi3G2r!tM%Gi3H2q!s2%Hi3I3H1!u$%Ii3J3H1!tA%Ji3K3H1!sM%Ki3L3H1!u$%Li3M2H!u#%Mi3N2!-[?$3Ni3O2q!s2%Oi3P2H!t~%Pi3Q2H!t}%Qi3R2H!t|%Ri3S2H!t{%Si3T2H!tz%!#T`$!'h3H!#bW7zO2SGG!#Vt%!~y%QGG!~z,O2SGH!#bW&80O2SGI!#bW45!#bW=5O3SGJ!#bW'GJ!#bW3GKeQE6!#bW$8QEV!#bW+6iO2SGL!tf&6h!#bW,GMQE}Q!#bD~!#bDr!#a2~@g!#_~2F2O8SG!,dX+!#^0w2>O2SGOO2Q!#^#'!#]C^6hf5!#]C~!#]Ci!#\qLF:QF=QF>QF?QF@QFAQFBQFCQFDQ!#Z71FFQFIQFJQFKQFLQFMQFNQFOQFPQ!#WU1FRQFUQFVQFWQFXQFYQFZQF[QF\Q!#Ts1F^QFaQFbQFcQFdQFeQFfQFgQFhQ!#R91FjQFmQFnQFoQFpQFqQFrQFsQFtQ!#OW1FvQFyQFzQF{QF|QF}QF~QG0QG1Q!#Lu1!#`aL!#MGO!#KhO!#J}D!'zq,!#ED~!#EDZG;Q@iQ!#B9~Q!#@G0!s+$s!s+$!4%p$u!s+$!v/%w!s+$x!s+$y!s+$z!s+$!&ua$|!s+$}!s+$~pB21!#?N%!#;]$!#;p$!#<'$!#:Z$!#:l$!#:~$!#;8$!#;J$!#;t$!tX$3;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!uT$3G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$!#<db8>O2SGP!#<d1P!#<d0Q!#<d'AO2SGR!#<d47!#<d=7O3SGS!#<d+S!#<d4TeQE8!#<d$:QEU!#<d+2JO2SGU!tf&2I!#<d-V!#<d~!#<dY!|:&!#w|9!#w'%!s632QCa!%7fF!#=&\!'>V%w!+c[$GW!#=88X!#UGZfQ4m!st-!#u/$!$'^V@DQ!#tU-;E!/2f+!#u-%!#tA3!#413!$3P+Q2IfF!#=V$!$'h-!#=V~!#=VR!#=+L!#>$M!#=V~!#=V~!#=V~!#=V6!#cwDR!#cw%Y!#cw,Z!#cA&!s/\!#cw:[!#?5o!#_]:!$BYIGW!+;y2G!#aiC!,9oD!,5\D!#dO,!#_c+]!#AE~!#AE[!+=8-8!,&0$!+=8+Q?@QC{QC|Q!#]98^!#]9~Q!#\}$!#\shbp!3;:&f!#\sN!#5i$!#CR~!#CR~!#CR~!#CR{NO2SG`!#CR1`!#CR0a!#CR'OO2SGb!#CR49!#CR=9O3SGc!#CR+c!#CR4deQE:!#CR$<QET!$<i,!2jC$y!0$0$Ge!'4L$Gf!ty,e!ty,!#Cbl`!tA'QEj!0%=+Ge!#?,0!#Yp~!#Yp~!#Yp-!#Cl+RO3SG!#Y~7!#Y{u@~!#YihGef=p+04Np+04b!#Yi~!#YiWg!s+$!$84'BQ1yQ6KO2!$#Q+1y!$#Q/!sF&SGh!,pF%!s6'i!$#Q+Q>I!sn,!$#K,GiO2Q2RQGi!$#K/Q>M!sU,!$#E,!sU%TQGi!$#E/Q>Q!sU,!#~o&Gh!$#?,Q>T!sH6iQ1y!sH+Gh!s:'C!#\]~!#\]~!#\]~!#\]~!#\]0!#F,2!,lr&DWQ!#Ew/j!#EA&!s/\!%-OA!#Et~!#EtJ!+Zo2!#Eq~!#Eq6!%+uz!#Enux!#En92TQ?H!#}\%kQ2TQAo!#~?%gQ2QfCQ2Tf=!-j;&!'8q-G!#}P'<!#}P\!s+>!#}Dv9!#}D%:O1O2!#}A%jQ6KO2fj!#GIR:!#GI$9fkfofpp!3TQ&l!$[X&!#mK$Np!27_&mp+06ep+06fp+06iOI!y7$!#}6&3U2r!#F#$Ui3V2q!s2%Vi3W3H!/Tt$3Wi3X3H!/U;$3Xi3Y3H!/UZ$3Yi3Z3H!/Uy$3Zi3[3H!#Fh%!#;>$!#HB~!#HB~!#HB~!#HBoXO2SGl!#HB1l!#HB-!#H?'Y!$fL6;!#H<=;O3SGm!#H<+m!$fL5<!#H9$>QES!#de,O!tZ+2N!#G{v!#GS^JQ:L!#GY$!#GS~!#GSK@fO3SGn!#GS~!#GS,A4!#GSh2Nf2!#z>~!#z>i!#AkL!#E1~!#E1~!#E1f!#z>z!#b/~!#b/Tn!#C9:!#`m~!#`mk!+w#1Q!#`O~Q!#^{~!#^{~!#^{~!#^{~D|!'jj$Go!#=_1o!#=_7_!#=_6=!#=_==O3SGp!#=_+p!#=_5>!#=_$AQERQ!'>\$!%3&$6e!#`J'q!u-'!zM%SGrQ!66Y%3>=SGs!tK+2:!'Vj$4tO3SGtO2SGu!%Xh%!$z3W!+c5DE[!~\A@l!$zM0!+b`ME\Q2T!+bK8!,Ay16O2SG!sx%!|I&SGwQBRQGrQGt!uw&!#}23!#|t$!uy,!u=?>4Q4jQ@!,9TBQGr!+S`1Gxg03?=SGy!wk,9Q1^Q!%5b~!%5b/!#A#$?uQ6pO3SGz!$~}]p!|,&@!0~>$!$~}9Q!%5]0SG{!wH&5]g03@LSG|!1-z'!1Ua$!2Xr+!#^g$}!1Uf+G|Q3sQ2Tg03@fSG~!s`,!4wh,!0y}'!xSa5gQ4jQ!1U_DG}!xS'SH0!4~v'H1Q!1TZ'29Q!1TE,1JQ29Q9EO2SH!%Oj$H3fAf1g03AHSH4!s[-tQ1<f1O2SH5O2SH6Q2RQH5QH!s[$7O2Q2QQ!s<+!s~%!#a^$O2SH8Q9!sD$H7!sJ3!0}e,6KO1SH9O2SH:O2Q9RQH6O1!1&k=9S!tP$5!,;`%!tg%;QH2QH:!1$W81JQ!1&?DJ!sS&!1$W41J!1$W8SH<Q29Q29!59]&9O2Q9EQH9Q9Y!1#b$f0O4SH=QH8Q9[!%NS2!3`}%SH>O1SH?!#8W%3sQ!s7%@O2SHA!$2t~!$2tP!v/&!{84!,N6D_!#M2T?uQ!-m0L59Q5fQGz!#7z'SHB!#8vB!#4Q@f!tL0SHC!tOG!,53,SHD!#DwH!vs&!}#%?w!+AY$Rf1Q1JQ?w!#4,$HE!|]%!'Lt$T!'B2%HG!&xO$53!sD%H!#D/4f0!}w&!sl$!,/s+fIO3SHJ!#5k,!#Ni~!#NiQi3\3Hx!#DL$\!}#&!1a\%O8!%da,!%E}-2>O2SHK!#=/%Q2QQ!#?x&Q!#?s-0QEcO1g03AoSHLQ1KQ2>!0/R%!#@2%!vi%Me!#Aw1E?O4SHN!#BJ4@!#BJ=@O3SHO!#BJ'HO!#zA3HPeQEA!#BM$DQEQ!#BM%:K!~i$D!#BM&H!%`q'>!,Zo$HR!uS6@!#BH,HSO2SHT!#BH_!,-nC!+~&B?b!#BHV|Q2QQA4Q2T!,]C:!%F'+2SH!z_%!#=p&HVQBRQHRQHS!#BCf@!~e$=V!#<nBHR!#BC1HWQ!#B>-!1gs$!%KmjA2!#A[HSHX!t=&@1QA4!#AN4SHYQ!%Kc0SHZ!%Kfl!#D3E@l!#D3$H[!#D3]]!~f&A3!#D3@!%LF0H\Q!#AW/?!#AW2?!#AW%]!}:%^p+05Df1Q!#AU+?!#?b%_!#AK&]O2SH!8_3%!s<+!sr%!#AK+aQ9!sD$H`!sJ3!#A;$b!#A;%_!#A;HH;QH]QHb!#A0_H<Q2?Q2!-q?&2?!#@W9cQHaQH?Q!#?}~!#?}~!#?}c!#PL$!#>W,d!#>WFH[!#>W,e!#6VB!#?SI!+C,+SHf!#?SU@n!#IN$g!#?V'@n!#?V%h!zh%i!{-$!#?M%4!+XB$Hj!#?M7HIp,1S!#?>$k!|v-!#?>~!#?>Qp!#?7B!#Y~'Eo!#?7%lO2SHm!#?M&!/=p%Hn!#?M,!#<x70QHlO1Q!#?H$1T!,1'%!#?H/o!#?H3BO4SHp!#?H4C!#?H=CO3SH!%Xs+H!%Xs3SHreQED!#?H$GQEP!#?H&FQEZO2SHs!uo&!%h'$2SHt!uF56~!#?@-uO2SHv!#Zb~]Q@@QE_O7SHw!#Z;L@DQE`O2SHx!z_/Q!#Y|1HyQBRQHtQHu!#>_f=VQ4jQ=T!#>_Ct!#>_2z!#>_-!,nW$!#>_k@@!#>_J{!#>_+@D!#>_6|Q!%jP1H}!#[l~!#[l4b!#>_%~!%-c0I0!#[oYC!#>b+SI1!#[rDI2!#>e/1a!#>e11a!#>e$I!~7%I4fA!#>b-1a!#>b$I5!#>$%I3O2SI6!#3D$!s<+!so%!#>b'I7Q9!sD$I6!sJ3H9O2SI8!#>b$I5!#>bKI3QI8!#>bb1aQ1!1Y3&1a!#>b8I9QI7!#>b~!#>b~!#>bg!#Lf$!#WaOH!#V8,I!&>T+!#VCXd!#VC0d!#=k$I!'3B$I<Q!#V$6Q!#Ud~!#Ud^p!#=LLb!#=6$I=O2QEe!#=6%t!#=67I=!#=6+r!+m7%SI>!#=9-I?!#=93EO4SI@!#=94F!#=9=FO3SIA!#=9'IA!#=93IBeQEG!#=9$KQEO!#=9&!6jf%!$7z+EH!#r_'SI!x\'2>!s>$SID!u_57!,I_%4tO3SIEO2SIF!#=O~!#UiD!%?e1!u0%G!%?h1!#qIN!#V#$1Jf!v=0!#>@>IHQBRQIDQIE!#UylIG!#>@BID!#>@1II!#>@-!,Tx$!t^%HXQHY!#<f2IJ!#<f~!#<f3@!1<R%IK!#qTeA!02W$!#qTIIL!#qT'Q!#qO-ZO!#qO/2_O2SIM!#qO4Q!#qJ9ZQ2_!#R>&!sb$N!#qUh5:!xjDM!xj'SIO!#qU'IP!#?=+6e!#?=16eQA7O2SIQ!~M%R!#?=06e!#?=%S!#?=&QO2SI!-/Q%!s<+!so%!-d#$O2SIUQ9!sD$IT!sJ3!#>w-_O1SIVO2SIW!#?M%S!#?MLQQIW!#?Mb6eQ6e!--v&eO2QA7QIVQ!1rAM9X!x^&INO<!#@'-XQIU!#@'~!#@'~!#@'J!#W:HIK!#?Y,Y!#?Y]!#V?0!|i%Z!z-%[!#?R~!#?R~!#?R?HK!#48%JQEb!#9m-!}2$D!#Ug8K!#?W'EH!#Ug5I\!#?T3IO4SI]!#?T4J!#?T=JO3SI^!#?T+^!#?T4_eQEK!#?T$N!&bN%2QQ9bQEkO2SI`!#Al;E!#U\,IaO2SIb!#mvi!#U=I|Q!#U21!#lk1Ic!#U2%IaQ!#Sf0!,WK$!#<L%{QH|!#im2Id!#iml!#QQR]Q!#Q>8!#h}0Ie!#h}0D!#h}2D!#Q>%f!yf%g!#h}4D!#9&%h!#9&&fO2SIi!zv&h!#8^+!%tp%!so%jQ9!sD$Ii!sJ3!#QA$k!#8r%h!#8rLfQIk!#h}cDQ2D!#=e&D!#QA9lQIj!#8<~!#8<~!#8<3!#O~-!#fnPI<Q!#f56Q!#f$~!#f$~!#f$%HnO2QEp!#OO?HnO1Q!#O?1m!#6i3LO4SIn!#6i4M!#6i=MO3SIo!#6i+o!#6i4peQENe!&f9;O4O4g03BOSIq!t2/!&^~$!t5$O2SIrQD~Q37QIrQE1!s/'3!s/'5!s/'7!s/'9!s/';!s/'=!s/'@!s/'C!s/'F!s/'J!s/'MQ38QIr!$jT-SIs!$ja2SItO4SIueQIuQ76Q5nQ5nQBpQ1CO2SIvQ5aO2SIwQIwQ5nQ!s7$p-0f0!sM+p-0f1g03CXSIx!2^f%5qQ1=Q5a!,/,+!&Zl$B!&Zlb!&i-&!&]|A?!&]|+SIyQ!&[0:?!sG%z!sG&!&^&'!se$SI{!s>'a!s>1!16o&!&[Q$?!&[QHf1O2!2>&$f!2<E$3]1si3^1kn200112A00012113]13^i3_1a!s?%3_!s?&2A12CpB013_SI}Q5q!wT%Q5q!wO%!&XW$O4Q1^O4SI!z&%w!sN7hQ2>!sN'J0!sN&!sW+!s8+!s`6nQ1T!s`+1!sN=zQ1lO4!,4\+SJ2!s{@r!s{+3!sN=c!tK/4!t|'4!t#?6f!sW+5!sN<8>!t|46!s{@j!s{+7!uL@v!sN+8!sv@c!sN+9!ut?!w{%ZO4SJ:!ut':!uL=N!uL4;!y%?!vz-<!t+'<!t+=X!t+4=!sS=^!sS4>!tY@x!tY+?!tY'0Q38QIwO1SJ@O3SJAO3SJBO3SJCO3SJDO3SJEO3SJFO3SJGO3SJHO3SJIO3SJJO3SJKO3SJLO3SJMO3SJNO3SJOO3SJPO3SJQO3SJRO3SJSO3SJTO3SJUO3SJVg03D]SJW!#52%!#4C+m!$MG%9Eg03EhSJX!$Db&EO2SJY!#F#&!#V2$>SJZ!#H6H!#Ot8?v!#Ot@!$MV$!-MnR?xQ2TQHE!-MZ>O:Q!#8$C=!#8$b!&z9&!#8$A:!&n~E:!&n~6:!&n~6:!&n~3:!&lGIJ[!&^o$J\!1GJ-O2SJ]eQ!s&&SJ^Q76QIwQI}QJ0QJUQ!y\'p!,IN,!yW&GBSJ_QJYQ!y=a!,IRB!$6`$!,IRVTQHh!,IRC!yBAJ[!&[v$J`!0bI-O2SJaeQ!s&&SJb!vT,I~QJTQ!vf3SQ!sJ/J1QJR!vx+!3,S%!0#c%!vx$H\SJc!vx/p!$eC'!#sOl!w=B:!-rp3Jd!$K`_ANQ!&\%-!#g2F=WQ6p!#kj$!+Fr%N!,w0$Je!#kxK!#KV$!#RW/!y8$!7`,%!4h'$2SJ!+f{&CgQ!&Z4$1TO2SJg!#Yh'Jg!#}W$1JQCgf!sZ$h!#la2!#LM$!#SN$!'Nq'1PO2!&]I-41O4SJi!zCQnO2SJj!,aH-O2SJkeQ!s&&SJl!yw-2QJQ!yw,!%C|%!#4p&1eO2SJm!%D&$Jn!sE$!%;t$KQ3n!#i0&O2SJo!sR&pQJmO2!s@/qQ1m!#ib'3s!#;o'1SJrg03J6SJs!#9R%JrO2SJ!$aqg!#im%!6l&C!#ks,!u&+!#ok1JuQ>B!v23!31='CQ1e!,l^$JwO1SJ!3&^'!sV+JQ2]Q1e!v7%!-Z]-!sp%y!&?q,JzQ>I!sG3{Q9k!#P_+Jy!#YH$J!%GM$!yk'SJ|Q>M!sa3}Q2R!tn&2SJ~!sl$!s7$!sl%TQJy!&@00K!%?l$!sl0K1QJw!uL&Jm!&@6-K2Q>T!sT33!sT-!9+$+!sZ,4QJm!sC'C!vx$!2MK%K5Q!v\,a!vV,1f!vV&!sN'6!vP-K7!vP$!sA'8!vJ0K6!vJ%K6!vJ1K9!vJ$!s[':Q!v9/!s[%TQK6!v92;!v9$!s['<!u],1f!v30=!v3$!sN'>!sN,K6!03f-K?Q1f!s='!v#$!|S'K@!v#,Jo!yW-p!v#%!sN+A!v#/BQ>I!sA,C!v#1A!v#&A!v#2DQ>M!s[,E!v#1!,KD%KA!v#2FQ>Q!s[,G!x^-p!v#0HQ>T!sN,I!v#-AQJo!sN,JQJp!s=&1!$|cQ!s%/!%BP1!0,,4!%Bb-!0+j+!%Bf$KK!sf4!1N@,!s/&!0-0&!-<1+2O3!%bS$KL!st0M!st&!s/,K!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!#Ab$!#OB6!s$~!s$~!s$YSKN!#D]+!&vZ4!+6O$D!+6O/4!s2-2!sU6:af>!sI-!s22!sI%`!s=/SKOO!+825!sy/^!-Dk-!sy9]!sy1P!1Yl3!s+%!+B\$>O2SKQ!tv<!0d~+SKR!#OjCY!#NnT!+~q$!&wI'SKS!#OeB;9!#O;A!2;/'1!5XK$KTO1O2SKU!t82VO7O8SK!1T6D!s=9!04CVF1!04C2KX!$9mH!,:-%!%FJ$c!02/$KYQ5!2QE/!-HZ$F1!1Ho$KUO3SKZ!$:9'SK[!uaZ!w[E!xRC4!09B'2Q!wV'\!#TRGK\!w}0!u?%]!u?[X!$={N:cQ=V!v~859O3QK\O3SK^!v~-_!v~~!v~K1!+{<$2SK`!{P+aQ;@!tp%b!vW~!vQ&!vL54fO3QK`O3SKc!vL-!2\xD!-LG\o!2Xe08O2!$C6$KeO3SKfQ4jQ!2^R'!z>BY!sS$o!#]8+Kg!u/}!t~%KTO2SKh!-R3$Ki!t|TKh!t|-!2\ww!tc&!2V,H!w6%!tc0k!xj~!1f:$rQ:wO3SKl!s-&m!vdUl!u#-n!vdxm!vdU!tc/o!tc}!wt+!xvG!tc0p!tcD!#3G?!2W{$!1]i'Kq!su`!y%&lQA]!#f`$K!-^V'Kr!t$`!#6s$:!/&x'Ks!suD!#8%X5f!-S',Kt!'8G:BO6SKu!&p\-!$`%V!#i|,59!0;A$Kv!xxH!s[%Kv!#?y$!sl+?3!}M0;<!#8\$5gO3!,6X'O7SKwO8!s$5SKx!s,%y!%q9~!s+$!+n}$N!s+$Oi3`5__x14pB013`!#lE%B!%V[T!s%/9k!-'>%Rf>!#_11zQJwQ!0<-'K{!#aS&KQAj!#h&+!#`\'f4O2SK|f?O2SK}!#^K+~!#`G-!sD$L0Q2Rf!31a%L!3yJ'SL2Q!t4,Jf!%5M$!t-,5O2SL3f@O2SL4!%XW'!t'%=6f!+B8'SL5!sn+f@!sf,6O2SL6fAO2SL7!sf+!+q-%R!+S_&;L!2RX/;M!--2&?S!s?0?T!--K,AQG!te$8f@!sb/T!1_k$!sI$!8[#%L9!2RC0;W!sJ02]f?!$NL$L:O2SL;!2R:&!+VU-B!u:%<!s,%=!t31^O2QL!,QR&Q1PfBO2Q!0;E-O!$<i$!sW%@!#op$L>!u<%!s3%!&uj'QL?!xW1!sN$!tQ%@!#o{-!s$%!vp%!s+YSL@!s51A!sV>!#st0!+r@X!2Qo,3`!#td$!s+$!0<-2P!$#R%!6x_$2Rf@!zv&BQ;Ef2f9f!4hj+!+3XIQ!+#U$Pf3f:fAf7f8f>f?fEfFp!+r1=3Ep!5sd%!+qz$=p+06@OQSL!+Xi/pB!%]r~!%]rC!#wsC!/|x6O2SLDeQ!s&'!#wr+3QJP!#~k4s!#~k$Q!#~fl!#}ug!#}N%P!072$LE!#:?MLE!#~''!#}uc!#}d5rO2SLF!~4,F!#}d$!#}Z@Q!#}=KJj!/xM-O2SLGeQ!s&&SLH!x>-4QJOQ!$6[7!%&'$9EQJX!$/}d!/8~B!%#~$!$6<SeQ2TQI;!$6<YJ\!$$P1LIeQ!s&&SLJ!vD1NQ!s805QJM!{n4!/mi$!{n~!{nc!44E%fO2O3SLK!{vOK!{v~!t`$SL!2fQ'QLL!{vt!/gA,O2SLMeQ!s&&SLN!xF-6QJL!xF,JnQJqQ6i!$,3'JrQJsQJtQJuQJvQJzQJ{QJ|QJ}QK0QK1QK2QK3Q!$#h4!3OL&LO!#|g+!/rt'1eQ6!&CZ%!sN+P!#|g,LQ!/ri%!sA%R!#|g/LP!#??$LP!#D\0LS!/ri%!s[%T!#|g/!s[%TQLP!#|g0LU!/ri%!s[%V!#|?+6!&Cl-SLW!/ri%!sN%X!sN,LP!/ri-LYQ6h!s=&1CQK@QKBQKCQKDQKEQKFQKGQKHQKIQ!#}9j!#ke,!#hXD!#fSD!#d:D!#bC~!#bC0@f!#bC$!#b&-L!$d_+!#Ll~!#Ll6p!#LcmKzQK~Q!#K532>O2Q!#Jy,!#EZ~!#EZFQ!#C`~!#C`s!/mX7O2SL[eQ!s&'!#5P+7QJK!#:p4k!#:p~!#:plj!#:p$\!#:pN\!#:p~6jO2SL]!#:p+]!#:ptj!#:p/^eQ!s&&SL_!xF-8QJJ!#I$4w!xF~!xFm1v!xF%`!xFO`!#I0~1vO2SLa!xF,a!#I0tv!xF0beQ!s&&SLc!xF-9QJI!}f5d!}f~!}fnc!xF%d!xFOd!}f~!t`$SLe!xF,e!}fuc!xF0feQ!s&&SLg!xF-:QJH!#NP8!%:;$A7Q!$^$'A7O!95v%QI!,Iv$>!$Wc~!%9|$!#NdR!$Wc$IZ!#Nd\!/d\,O2SLheQ!s&&SLi!vX1GQ!s80;QJF!$PH1!'xH$eO2SLj!#_D%kQ!$PC/_!$P%,Ll!sR&mQLj!$PC/LnQ2J!#J6,g03KQSLo!#J;%>B!t7-p!#Ij'!s;%!#Ik&!sy$9D!sP-q!#Il-rQ>I!sB-s!#Im0q!#Im%q!#Im1tQ>M!s\-u!#In0q!#In%q!#In1vQ>Q!s\-w!#IG,j!#Io/xQ>T!sO-y!sO-qp,1!sP-zQLj!s>%Q!'j+%!4&\%L{!#Lr+!'yh'1eQ2I!'iy%!sN'|!v+/}!'y]%!sA%!#i:/QL|!v'&|!v'1M0!'y]%!s[$M1!v&1|!v&&|!v&1M2!'y]%!s[%!$P;,2I!v%/M4!'y]%!sN%5!v$-|!'y]-M6Q2I!s=&!v#%!yl'M7!v#,Ll!y--!$T5%!sN+8!v#-M9Q>I!sA,:!v#0M8!v#%M8!v#2;Q>M!s[,<!v#0!s[%TQM8!v#2=Q>Q!s[,!$P5,L!$Sj/M?Q>T!sN,@!sN,M8QLl!sN,AQLm!s=&1!#OI~!#OIP!#N]a!#t_$Ki!$5z'!$5a-MB!#PM~!#PMMKh!$3j'!#PM-MC!tnD!$2%~!th&9>Q!$1h-M!2B{+!#x#%ME!#R9~!#R9~!#R9$!#wP,?D!#qw,!#w<,MF!#R]2<!#vl$!#R]-!#vE,>Q!#v1,!#qa1MG!s5/!s+2!#S,~!#S,~!#S,|N!#S,8MHeQ!s&'!#?9+<QJE!$sN4D!#HE&_!#jJ~!#jJ/i!#jJY!$sI]J`!#jO1MIeQ!s&&SMJ!vD1DQ!s80=QJC!#Bi+LkQLnQGf!#e/-!#Ar'LpQLrQLsQLtQLuQLvQLwQLxQLyQ!#?;4!'0Z&!$en+y!#<7+Ge!$en%!'2B%MK!'%`3!sc$!#<1/K!#<1%K!#<1/!'%`%!t:%!#<'-!%KL%MKQ!'%`5!sU%!#;U&GeQ!'%`3!sH1MK!'%`/e!s:'CQM7QM9QM:QM;QM<QM=QM>QM?QM@Q!#<F~!#<F]!#;B~!#;BSR!#;B3!sh+!#9S~!#9S~!#9S%!#9/7x!#9/0!#8_~!#8_~!#8_~!#8_=X!#8_9LeQ!s&'!#5/+>QJB!#5/22O!#5/d!4A0%!#MA,?!#MA,N!#MA%!$6r%MM!#5/0!sc'!#5//!4Ec%MM!#5/3!t:+!#5/-!,~-%MM!#5/3!sU+!#M/'N!#5/1!sH4MM!+7|,Q2N!s:&!#5/~!#5/~!#5/~!#5/O!#rr5!#5/~!#5/~!#5/F2>O2SMN!#52~!#52~!#52~!#52I^!#529OeQ!s&'!#52+?QJA!#Fk3!/V`$!#Fkji!{OG?h!%5Q+!/dqUTQ1JQ?!'6\$!#F~bx!#F~/PeQ!s&'!vT,0QJ@QJbQBI!s8%O2SMQ!/FnD!s$/g03LlSMR!tV&J[Q!%Gn$I~QJVO3SMSO3SMTeQMTQ4sQ4U!%H&$MUQMSO2Q1zQMUg03N2SMVQ1Ig03O9QDvQ38!%UO%Bp!u>$37QBp!4{'&!%4a$MWQ38QBpO1O!5-X'!/2j'!9~n7!s5-6[O1SMXO1!s$;!sx7!<&s0!/2G'!sm=!sk&2zQ!5-N'O3O3Q38g03P<O1O5SMY!uJ$!s%~!s%68cO1SMZ!u-;!s$USM[Q4tQ37Q35!s/,3:!s8E4tQ38Q35!$vp+SM\!s,%]!v^$?!xR$Q;j!xp$fO2SM^!s?6jO2SM_!s?6|O2SM`!s?6!1@k'Ma!sD6yO2SMb!s?58:O2SMc!s?6?O2SMd!s?/!t#8cO2SMe!sf6FO2SMf!s?6=O2SMg!s?6KO2SMh!t@C8TO2SMi!sM=!s[8d!-:H$!s<&O1SMjO3!s$CSMkg03QASMlQ2wQBrQDw!%Mq&!%NpZ:!s@'!%Np@!:1q$!%Np@;O!%Np5!s_$!s;'a!s;7U!s8&!%Np9O2SMmQItO5O7Q!#5G$ndQMng03RMSMop,2fxQ1IQMYQM[QM]QMk!v9&Itp+06?!v;];!v;7H@!uz><!uz7<!uz7<!uz4<!uz<SMpQ7B!%Qm$Q2w!5EK%=Q2yg03SXSMq!|~$zO1SMrQ!#7t+W!#8&'MW!s='n!sF-YO1SMs!s7-ZO1SMt!s7-[O1SMu!s7-\O1SMv!s7-]O1SMw!s7-^O1SMx!s7&8M!s/'d!sI'!52T%!sW+7K!s4,c!s=-M!sK0N!s40O!s40P!s4,{!s/&B!u]+h!tO'F!s/']!sa-V!so0!vN,8V!s=-Y!s=+Bm!s=-[!sb0\!s40]!s40^O1!#<<+!s$ISMy!sA=zQ37g03TaSM{g03UgSM|!,@X&^Q8d!/J#$M{Q!s=%!5=4%3VmSM}Q8TQ8VO2SM~!sM0!56S%g03X5Q2>QM}Q8K!/Ny$2!sO2!559%uQ8:!sG%!t=1!5@E%uQ7j!sE5!5AF'uQ7f!sE+8QM{!%oJ/N0O3SN1QMZQ!,N0$!,Ps'!,Pb'!,PQ'!,P@'!,P/'!,Ov'!,Oe'!,OT'!,OC'!,O2'DuQ!,O;11WQC;!u+%!s=0!#Tz%!sB8X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=85h!s=87I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9!yC97!y#97!y#97!y#97!y#97!y#97!y#97!y#&!,W>:!s$cSN2!tA$}Q7s!s/'q!s/'!}?%}Q80!s/'A!s/'O!s/'Y!s/'_!s/&E?!s/'B!s/'E!s/'I!s/'LQ38QD}!#3<0!tk4Q!%}U'D}O2SN4Q!,M^$!t=%7s!vM%!s=3q!s=6Y!sT9Y!sT9O!s=<sO4SN5!s@4A!sW9A!sW&6!s@3!5K5$!sW50!sW&7!s@7!sW67p!sW&8!s@7!sW$8QN4O1SN9!v{3!w,-N!w0'IwQBpO2SN:Q5q!s4%QJ?!#:2'!s=0!5N''!sB6=!sB><Q8T!s=6;!sY>:Q8K!s=69Q8=!s=68Q8F!s=67Q7c!s=66!tF>5Q8?!s=64Q8:!s=63Q7y!s=62!t/>1Q7|!s=60Q7j!s=5I~Q7fO!xA%:!#?r@SN;!s1&9SN<QBP!#W&%4sQ5ng03Y=SN=Q4U!/rn$2SN>Q5qQ!s9,Q!s[$O4SN?!#W0$N>g03ZFSN@!#H{+4t!#H~%!#L?4M!y[$AQItO5SNBQ!/t$&8QN?O3dQ4ug03[GSNCQ16f0O1Q16f1O!9Vm$zQ16f2O1f1f0!/zt'6tf3f2O2!s/%!1l4$N!&jE%!sI,!/B\$!s/$0O2!sc&6f3O1!sA$!$'-&NEQN!'z6$6f4O1!t$$!sB&g03[e!5oD%3f0n20!&3O&12!s-%0i3a2b2pB013ai3b2b1!s2$bpB012CSNFQ!uM4NEpB113a!s+$bpB1!sO$Gf0Q1<Q2xQ20Q2wO1SNH!&<5&w!w>%!uM$!sK%!uO$Q1<QNHO2O3d!&Qs%rSNIf6f5f4f3f2Q9;QMUQMS!s+$!#\i&!%xn$@!%xnb<Q!#Mg5!#P|4=!#P|E=!#N$6=!#N$6=!#N$3=!%xnINJf0O3i3c1l!wg$cSNKf1QMV!{%6NBO7f0O6O!:n?/g03\ISNLQNJg03]NSNMQN<O1SNNf!80@%34Q!&;2$!<Z3$3^RSNOg03_ZQBrg03`bO2SNPQNNO2O2Q3:O3SN!/oh&!5il'!8#L%SN!:3x+120!tP%aeSNS!&:2%>QNJQN<O4!5o9:!8%=%6!8%=$SNT!5o<-0Q;g!uA%biSNU!uA&VO2O1g03ckSNWQNJ!se$g03e2SNX!sJ&!67R+O!%#:%!5kS$!vK/QNL!z#&A!z#c=!z#I>!z#F>!z#7>!z#7>!z#4>!z#KZQ!y#0!xN5!6lW%SN[!xN2Q!xI+?QNZ!xI@!6nC%6!6nC$SN\!xI5ZQ!x<%QNWQNZ!s|&!x&9Q!5uvEB!t@&@!t@&]!5uy0!5ul7@Q2:!5t@+Iy!vf%2O!5u<2Iz!s@/!5tt-I|!s@/!5t]-I{!st0!5tN3?!%'H$!sG&SN^Q2@Q7!7&BM6D!wn%!wk/O2O2SN_!{Z,f0!{V3C!{Vc?!{VI@!{VF@!{V7@!{V7@!{V4@!{VK`!{VC!;pH%SNa!{V<AQN`!{V@!;r1%6!;r1$SNb!{V5`!{V/`!s|&!{V3!wq0D!wqc@!wqIA!wqFA!wq7A!wq7A!wq4A!wqKcQNNf1!wq51{!#A}$!ww&F!ww'd!ww<BQNc!ww@D!ww&B!ww&e!ww+1!ww'c!ww/c!s|&!ww1!#4GF!8':%6!8':$SNf!#4GED!#4G/!x,BC!x,,SNg!tv$!#4r5!xA5C!sX%h!sX/!6'$7!t/$SNi!sO/!6&x7!sO&j!tR0!#5P3C!#5P$!sG&SNk!#5PS!8-,9SNl!#5P/!|W+F!|Wc!-9l&Ng!s/'!sR'Nj!s/'i!{Z0C!{ZKmQNNf3!{Z86!{Z-!;xD%SNn!{Z<E!ud&G!udc!sa&!z6CD!#3=ED!#3=6D!#3=6D!#3=3D!vaKo!~H@!;|v%6!;|v$SNp!}6+4!~H'o!~H/o!sS%!~H4!we47!we-!9Z:%SNq!we<F!we&H!wecD!weIE!weFE!we7E!we7E!we4E!weKr!we@!9^l%6!9^l$SNs!we+5!we'r!we/r!sS%!we0!#7,F!81h%6!81h$SNt!#7,EH!#7,NG!w6,!tq$!#7&GG!sU3!#7#7!t%$!sL/!#6|7!sL4!#6y4G!sG0SNu!#6ySLf1O2SNv!#6|6w!#6|/!|<29!|<$NvO3SNx!|3<I!|3&K!|3cG!|3IH!|3FH!|37H!|37H!|34H!|3Ky!|3@!<,x%6!<,x$SNz!z{+8!|3'y!|3/y!sS%!|32!w--J!w-&L!w-cH!w-II!w-FI!w-7I!w-7I!w-4I!w-K{!w-@!9e=%6!9e=$SN|!w-+9!w-'{!w-/!#8J$!w-/!#49F!86$%6!86$$SN}!#49EL!#49NK!w4,SN~!tr$!#4<GK!sX$O0!sX/!#4?7!t/$S!#3S$J!#4B>!sO&2!tR0!#4E3K!sp0S!tv%!#4EO!88s9SO4!#D@0!{f'!#DH&N!{fcJ!s@&N~!s/&O0!s/'!{2'!zi2K!ziJO5!zi@!<4V%6!<4V$SO6!y[+<!zi&!uX%O!uXcK!s@'!z2AL!~@FL!~@7L!~@7L!~@4L!vUK7!}W-O7!vA%!}W0!vn9!9gl%6!9gl$SO8!vn+=Q20!$4`$O9!}S9N!}SOM!}S-O:!uQ%!}SGM!sX%;!sX/!}S8!t/$SO<!sO/!}S'g03f5SO=Q2>!}^0!sZ&>!sZ,!}`9M!}`%!s}&SO?!}`2SO@!''D+!w/-!vm3!z]+P!z]cL!s@&O!$>]&O!$;Q&O!&wc&O<!y`0M!y`KAQMrO2O1SOB!yc$A!xZ%N1!ycD!70q%6!70q$SOC!ut+>Q!y[;O!y[ONO!#EC/M!yXHN!sU3!yU8!t%$!sL/!#8#'!yM5!sR2!yJ9N!su0SOD!yJ2!#7[$ef0O1QO@QNFQ!#ss'{QO!+4R'z!#sk2{!#sk'O9O!#sk/OE!#EN&|!sP$zQ!=Y2%<!sm$dO3QO9O3SOFQ9;Q1=QO9Q1=!x;;!<>I%6!<>I$SO!sC+f@f0!x:9Q!x:=D!;BK$6O!wyHP!wy'O!wy?P!wM'!sL&SOH!w|?!sU/SOI!#;o$J!x&8P!s~-SOKO3SOL!x,2i3d1bpB013df1Q2{f0O6!vi;!8Gm%6!8Gm$SOM!vi+?!#A0;P!vj=;c!v;%N!vjHO!vj'N!vj?O!v;'N!{e<!5C9%!{Y>O!si0SON!vR2g03g=SOOQ;dQOJQ;d!vO;!9nm%6!9nm$SOP!vO+A!vO<R!#3ONQ!#:+-Q!w6$!vkHQ!sX%R!sX/!vn8!t/$SOS!sO-SOTQ7!$%f$!vY5!%tH&!z0%UO3SOV!#373013cf0!w^'IO2SOWg03gYQOIO1SOX!zA2!}j/!vV0!|7%OW!tY%!{G%Y!ws5i9SOZ!#INC!7<^%6!7<^$SO[!#INES!wsOR!#8D0Q!wpHR!sU3!wm8R!{]'Q!{]3!#3@-!sL4!x-5R!sG0SO\!#IBS!7?E9SO]!#IB&fAQBR!xO1!|#;!z%$!u@6!zU&^p!{X/EQ!z/%_!u&6!#Wo'AQ2}O2SO`Q2~O3SOa!sD23!|#$bQ3!uu$c!uZ01{fC!#al,!9y'5SOdO2SOeO2SOff0QBRQOaQOeg03iSSOgQ1=QO`!#Ay/T!#AybP!#A^&!sW&QOR!s/'^!s/'S!#Ay/Q!#AyJhg03j1SOiQMz!vV$O2O1Q2~f=Q2}O1SOjQ4sQ1=Q2~O2SOkO6QOa!#='%2~!vQ$zQ1=f0!w3$!#9\$QOkQ1{fB!sv$f0O6SOli3e1!+^p$e!vQ$cQOdQ!vL&!0vx&OhQ!tV%31!tV&32f=Q3!xw$m!tV&3!z$$nO6QOc!tV&32!tV/32!tV,n!tV%31!tV'o!tQ&!xb$f;f1g03k5f1Q39Q39Q4uf0O5O2i3f2Hr!sl$f!{8$0SOp!'Bx&i3g3Hms!sp$g!s+,2ri3h4__rc!s:$h!sd$gi3i4Hinv!s4$i!+OT$n211100001012!$7v%!t4$ri3j3Hf!tG%j!sSEk2HR!sR$k!sRC!}M&!sL&0!sL-122000i3l1e!u-$li3m5Hacc!uW%mi3n4Hac!uK%ni3o4Hsok!s4$oi3p3Hfb!s3$pi3q3Hv!s3%qi3r5Hpin!sk%ri3s4Hsc!+ei$si3t4Hsc!+HW$ti3u2Hz!u=$uf0O1Q3EQ75O!2GR,!6o9+!12]'!6mb'!$Uy$rO3SOqO2SO!130'!13B'!6lr,80Q!sL%sQ!14'2!14='!14O'!6kV0!s^%!s{'!158+!15J'!6j20!sU%u!sC'!163'!16E'!16W'!16i'!16{'!175'!6gt0!sy%v!sC'!6gY3!6g8-4t!6g8%8VO4SOw!$A%'3SOxO3SOyO3SOzO3SO{O3SO|O3SO}O3SO~O3SP0O3SP1O3SP2O3SP3O3SP4O3SP5O3SP6O3SP7O3SP8O3SP9O3SP:O3SP;O3SP<O3SP=O3SP>O3SP?O3SP@O3SPAO3SPBQ!6cM:!2E;&=Q9<Q9CQ9HQ!6_g-9LQ9PQ9ZQ9\Q9]!'Tc~!'Tc4<Q:=Q:>Q:?!,FWP!s%D!&hX$!&v;8ZO3!&uo&P!sP4!3}o'<8Q:S!sP-D!sP&!s/,C!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!&vA~!&vA~!&vApQ!&v><KPf4QKOO4f2Q:b!0-E;5!&u=+!&t4,!6G-57!s~'Q!2;S2O!0Mt~!0Mt'!&r[V!%bo$A]!&qT$!&rf1PE!tcD!0O7D!0:Re!0O{~!0O{~!0O{X!690[;5!0MO0!sdR8Q!63`0!tl:!0O_~!zjA;<Q!26[/PFO7SP!3Ac+;CO8SPHO8!s$E!%Fb~!%Fb?!#E^R;Z!0@o+DPQ2SO3!&_{+PIQ2Tf?f4O2QB!63',6f9O2Q=8O!62z&;O!&]],!&]:-?!60^';R!s?0!3qr$^O2SPJ!sI+UfAO!&]R/!9jX%1JfD!04t$!&]E/L=!sG02]f@!+4F%!&]9&!&]m-CfBO2SPK!s,%L!t&1^O2QPKO!&]m+!5@,%G!<,O&=Q1JfIfJ!sI$!61P2IO2!619$!s7'HO2fN!t-+E!uW%]fF!tm';\!sR$RQ!61M$Q2TfDfE!s{0Q1JfCfDO2SP!%S1%PM!+?p2!s+~!s+4!%L'~!,I<+!610[;b!#lM1Q!60g2fKp!60ir!'{Y$!%Hy$!,kK~!,kKP!<EF$!'{}%!6,@';meQ!6%R2PA!6%RE;oQ;pQ!6$Z<!#3d>!#D[$!#RD4=vQ<<O3SPN!#Qu'O!sS3!4yh';s!#RG0P!#EZ&P!sY4!4QY3!4zg+r!t@&QO3SPR!su-S!su'O!s~3!s/,O!sJOS!sJE!u$,X!'Lc5!tm%!to&!ss=S!ss3<2Q!5w1+PT!s`<!tL>;}Q;r!tL-SPU!sd'!sv=!sA,S!sJFT!uHE!tC,!snY!t^F!uz,!'P|3<4QPQ!wH6O!u/F!yZ~!yZ3!t^~!t^X!#]8+W!vg,<<!ya-V!u#F!sJ>V!sJOS!sJE!u#5:XQPN!u#-W!sk=W!s/4!sJ~!sJ~!sJZ!#UR~!#UR~!#UR~!#UR%Cvf2QD3O4SPX!#UH99Q<@!#U6,ALf9Q<DO4SPYO4O4SPZ!#T}B!#S@D!5{kD!0%NE!05ZC!0%pE!-LfC!0&:~!0&:p!4LC[<b!2^M$P[!#QqZ1Q<gO7SP!-DTD!#UxC!5n5O!#RMF!#RKu!%qiU!#QS$K!%6\%!#R#1]!#Q,+1Q<q!2`i+A!871$2Q4wQAgQ??!#Qq+D!-R}&1Jf3Q<y!0^:$!sQ&l!sc$j!2_\%!sY'K!0`9/<~O2!2_V%Q!4E]'7!0S_$!4EE&;L!-#J$P^Q?UQ?VQ!4Dr$;^!0{'&GA!0{'&?X!0{'&D?Q2]f!+bQ%P_O2Q!0z}$;_Q2T!#PD$O2SP`Q!6ZR~!6ZRo!'/C2!5iNJ!#O[%!2`b+\!s5&!#PI'!2`kF!5iZVN!{J$!%q]&!#Mz$=<eQ!5h9/OrQP!3HA,1!#M=H:YQ:TO3SPa!#?n%b!#<h&!s/~!s/~!s/~!#?nh!#=^<!#=7%K!'`b'!/Zb;AL!1;G2!#=Zd!5fWD!5e-D!5ckD!5b1D!5`nD!5_P~!5_PNP!4$i`!5@m1@fO3SP!'R]'!5]S:!#;HrQ!#31=!#:h'=]f9O2QAd!#9t'=[!2t5,!5\W-DM!s?'=c!0s>7:O2SP!5[Z$Pe!18D+QPd!sS45f;O2SPf!s,%g!2si/;HO2QPf!sZ46f<O2SPh!s,%i!5_O'lQPh!sS$=!sj+!tw$G@O2SPjQ!/:2$Ar!1:8$=O2SPkO2SPl!t+0;!1sc$Pm!5Xl$PnQM!#eQ+<!4+'&QPm!/_]%SPo!#dqi!#;3U!,qI,!#cc-!2Mr7!#:z1!#;H'!2t]Ue!0i70!yG'pQ!5[q$2>O2SPpO2Q!5[c6O!5[c3P?!#:rS=vQPa!#S_'q!sE3;~Q:T!sE+r!#80&!s/+q!s/4!sJ>r!s/~!s/W!u&G!sJA!#;,w!#QU-!#:k6<D!#:fk!#KZC!5XCD!5WRD!5VaD!5UpD!5TU~!5TUN!#:f,!5SN8!#9j~!#9j;>8!5S3&>6!3->$!#Lg&A!#MB/3mO2SPs!sI,!4mO$>9!#MW+2TQPe!#MD&DN!#9a0Pg!4l@/!#9N4Pi!1K&'P!#9;,!#9&$!#8n'Pn!#8Q$!5S-%!#8F~!#8FE!#tz0!#8AG!#Ll,!#8Fh>=eQ!5RF2P>!5RFH>?Q>@Q!5Qr,!-<GX!z#?!s%%!#5M$!#L|+!5MC$TO!+>U&>\!-Z0/Pt!sX:UO2SPu!s['!+>A&>\O3SP!#ru'|Q!5I]$!st+!6cC&!s/,t!s/4!sJ~!sJ~!sJh!w'+!vx+!vj+!#v|+~QG!#9k+!vu%x!sfN!5J6+rQ!5R4&!sq-y!u7=!sA+x!u7W=vQ!5Th0P!5pg&!s/,!tB5!sJ~!sJ3!v[?!#tu3!6z?4!5M}+!5vy,!s/&x!5Mt?P!6t{&!wCb!sA,!snG{!sJ=!w_~!w_W!uNQ!v>>!#4+~!#4+~!#4+{!+A^~!+A^~!+A^qP|!#]:7D2!#sr%!3^G-!09A'!1p{+!#IV&8Q:`!$Ih&SP}!#IPB!4J1D!/q'E!$Ik[;<!+8A$!$Ik2!#JID!-nLD!5FmC!/s2E!-o8N!sH:!/sT~!/sTp!#uQ[>|!1s2^<f!1s2G!3/s~0!zjA!3KV$!7Xj+Q0O7SQ!#QA+!5?oDO8SQ2O!$Ik~!$Ik$!$IYQ!/%g$!3U5$;!,BZ%!#Lq$SQ3!-Z]/;!+%@'?;f<O2SQ!&iG'SQ5!$J;&O!#w:1Q6QD4QD5QD6QD7QD9QD<Q2TQL8!#us'L9!#u~+X!s1%!7RY'4|QP!'$<$fC!-vE&2QQ;[!#u{$QQ;\fKO2Q;]Q;^QP`!$G?0!'Fk$Q7O2Q2RQQ7!$G@~!$G@3SQ8!s;2!$GCf!$G11!5;LW!#Q6%!5;V0f9p!5;XrPSQ9!#QO-!s+$!&m&H!#vh$?^eQ!59m/OsQP=Q!59h;2?!4Qi0!50RI@m!&k]D@o!x/%!3J<7Q:!3J9-?qQPpO2Q!5306Os!5302P<Q!5-,1P;Q!4|}1P:!3G+06QP9Q!4si-OtQP8!#f+/!'XCT!4rNg!#pU+!4qyS!4q`'@JQGOO2Q!4q38Q!4pu:!w:$!4pj6Ot!4pj2P7Q!4i^1P6!4i^E@WQ@XQ!4i2-!-q#L!#XjO!#D6,!#CEf!/iK,!#9y~!#9yZ!#9^32>O2Q!#9T-;Q!#6J~Q!#4Ta@jeQ!4d$2P5Q!4_Q-OuQP4!4_Q<!#4f2@pQ!#3Y0@r!{E&!#qo6u!4_F2P3Q!4]c1P2Q!4Y=1P1Q!4Pe1P0Q!4PN1O~Q!4I:1O}Q!4As1O|Q!4>;-OvQO{!4>;7!uZ+!4>;+!uZ1A>!uZ%!4>06Ov!4>02OzQ!48=1Oy!48=2Ox!48=ZAFQAGQ!47@:!{3?!#R2$!$Ss-!7No+Q<!sE&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#Xo~!#XoL!#:4'!1Y1D!#Ug9AOO6SQ!#v9C!1YM~!1YM~!1YM~!1YMA!4&b]AvO7SQ!#zL+!4&b~!4&b-!#6F>Ab!#PR,?!1Z;>!4#t$!$2^&!1Dq$!4#_~!4#_F!$1w9!4#V~!4#V,!4a36AteQ!3~@/!%C:+Q!'{vc!~/F!#_O+!~x;xO!5+2P!'zz,Q?QAyQAz!yI+!x0@7Q!3|[13EQA|O1!#?[3wO4eQ!3Z{ZQ!3Zd9PBO3O4SQ@eQQ@Q!3Z_$!3ZO'OwQ!%H:2!3YV3!%Hp+PQ!%IG2!3YVN!%J[+!3YV<!%KV+!3YVE!%Lc'!3YV4OrQ!3Y8VSQA!3X~5QAO4SQBeQQBQ!3I?'BzQCYQ!3;e?!#KS2!#<L$:MQ=w!$l0%!#<T&SQC!#kO25!$`394QCvO4SQD!0}g0SQE!$5gC!#cTC!0Z\[CcQF4O7SQF!sgZDCQ!#ch$!#Uj+!3;g$!#8S[!#Oz=!$Z1&!6_c%!#au0H!%&H%4O2SQI!#aL+!sV$5O2!29J$SQJ!2rv%T!2G[$SQKO2SQL!#aC&Kf4!$D/$QM!#a6?!#8:<!#__+!41F'8O2SQN!13V%!#7_%!1_+&!$1B$5p!1^d/hO:!#4#/!39j0!35^-!32T7!3/G,!$|@P!3/M$CtQ=vO3Q=w!#KW'!$qL&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#KW~!#KW~!#KW2!#z@E59!+vW$!#z@0!#6XY<dQ!3-k~!3-k~!3-k|!3-3P!w6QgQHC!w6-!3-<8O!$n^~8!$nUM1!5\o$!#;J-Q2Qf:Q2Rf4!3-o&?@Q?CQ?GQ?IQ?MQ?QQG>!$G,%;f9!4#7%!/mA$fEQ2Tf;f!3Hv'<!3,ef!#;xH!$l:Gf0QQN!3-$X!#<`1f5!3-4Q!#=$$!4#70!3-96C}Q!3,~~!3,~[!yg@!s%'!#7X$!$Y8+|Q!9/n+Q!%'2&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#>=~!#>=U!#NX/!s+-:\f<!,S9,!3,]']!s=/!%^x$!9#2<<!s\'`!s\2!9#$4!$^KJ!%^ff!%]mg!3,~~!3,~~!3,~q!$94F!8n@D!8m1D!$a'q!3,&D!%[j~!%[j,!'{B];DQ;EQ!%[J$>f4!$ac+L!2fn$TQ=0f=!$a|-P!3+L+!s?0;K!3+8+!8fn/D;!%[~+!3'y%!sY'Q!s@'L8!8f40;!,:x'PJ!,:K&!#W0$@!$9/%D!6N4'\!$9C&?Xf!-_G'!,8l%P_O2Q=4Q2QQ=7Q2T!8d#$O2Q=9!#Bcm!s+A!$%bfN!#C;-!s+$P!%YE+!3'~Y!#CG%!3+0'!3'l2fLp!3'nhP!#Cj,!/}0~!/}0R!#ZlC!#<_$:MQ=x!#c%1!%,cB!%r+2<@!9;C0!$Os-C!%rb;<F!s\3!$rGf!3+/}DL!3'l1!sdP<cQPF!sd-!2jb-!#6Fi!#OyEP!8pY&5O2SQQ!$50+3f6O2Q1Jf7f8!&EE$Qf:!#3t%3Q1Jf8!$pZ%!%g`'f<Q2Tf!7E?&2RQDFQ!2jrG!#39N!#O0/!3+n'DG!#N^1Q!3+O-f5!3+Q1!#NK$>!vr$!#NK0!3+VA!#9^>!|M+<<!#L`%!2tj&!s/]!#Fx8!}EK!3d|,<H!|Zg!3+>~!3+>h!3&<F!%KxD!%KYf!8:F[?1!~v1!#BV:!#BJo!#B20B012li3v4__p!sv$3v!{lKP]Q!88w'B?!%KY+!4]J%!s@&<s!s@'?A!1JL&!#A#$8O2!#q-+<zO2!$|D$QQGA!#BO$!%t>&7O2!#Ak$!s7'>O2fC!3cP%QfFQPk!t0%!$Se$!$U\%S!$|^~!$|^?!#@\/!s+$lpB113v!#4y%!3'UD!#570!#]0+!%J5'5p!3'fN!#5[$H!#5[-!$&{2!#5>@!$>s%8!#rB-!%hu&!s/]!#5IA!%\6g!4lg~!4lg~!4lgod!4lg$Q!#l#C!%YSD!#P4,!3+88!#igy!zgA!%2B$>7QAdO2SQVQ<vQ!1Vw$1Jf4Q=bO!4jQ%QWQGkQG=Q!1Vl$AQG?O2SQXQ2TQDSQG@O2QPlQ2RQQ!3+Tg!#3IZ!#iB%f0!2^fG!#35W!3+cBE!#Aj5FQCRQ!3%_-!2}o<Q!#3^M4!$KS-Y!#3$&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!#~z~!#~zw!$K7~!$K7~!$K7~!$K7b!$JN,!2}^~!2}^+!#5?>!$J@@2QQ=j!#|6$!#as$!2}Y~!2}Y@!$J7T!2}Pi!%Ch/p!2}P;DZ!#F/V;~Q=x!#9O'!1;m&!s/]!#TRM!#TG&!%/G6!%{n$!$Bfe!#F[~!#F[~!#F[W!#F<D!%&ff!%%r,!2}q:!#F`~!#F`;QHQ!#FU'!#FC-QX!%PF+2Rf<!2}vl!#3R[!s+$!#F9J!$0C9!#F9^!#3`%!5WD0!2~,=!2vk%Q!2rt%!2om&Q!2m&?O!2m&%Q[O4SQ\Q2QQ!2l^$!2l:$!2kn$E:QESO2SQ]O2SQ^O2SQ_O2SQ`O2Q!2_4$Q\QQ`QBRQ:KQEkQHZQ!2Z{&HmQ!2ZM-O!2ZM6Q[!/B+<Q[O3SQa!/B+'Qa!0\F4Q\!2ZM&Q_!s/$rQE!$IB<!$Q3,!$PT~!$PT+!$P5D!$On,!2ZO$O!$OntQHQQIQQJQ!$Nt+JQQMQ!2Zt7!|II!$Nr5:O2!$No0;!{p%:!$No$7p!2[X'p+05j!$No1EuO4QEweQExeQ!2WG0Q^!s/${QE|!1sP~!1sP\!#5O5!$`x3!#<G,DB!4lc-!2VSC5!3ok%O4SQ!2b,C!2TID!{=E!%?/<DC!%?/^!3nb]DLQQ0!sd-!1_&$O8O8SQc!#:l_!$&~H!#ep'4!|C&!0{,+P]Q!3jb$!0]N%;F!#gT$Qf;Q2T!3yG$!#fZ-5Q!1`47!s++SQd!#:YK!-9I3!}B'QO2SQe!0|H7!}Q$!'>G&Q1ff3fNp!0|Y'p+06AO=!}Q-!#~T~!#~TR!2V;v!1Bi~!1Bi~!1Bif!%g=_!-}s3;}O3SQfQ!803$!#Ky%g!#KC&!s/\!#Ky8SQh!%70M!#H=:!2F?GiO7O8SQi!#I3Cr!#6zd!2Fa~!2Fa~!2Fao?1!2Fa~!2Fa/!#MC,!2Ey2O8SQj!s1,kO!%P0~!%P0_f<!%P$+lQQ5QQ6Q?G!#ZJ%2TQ;I!%Nz$P^!s4$M!s4%D=!#yq$2Tf@!%O#'TQ1Jf>f<O2QL:O2QL!2iG$R!#zR%!$?1$?!sR/!2E4]Qm!sA=n!s;2!$<Xf!#F3+!1f|\!#</$!1g-1fop!2D}YKSQ!%@M$!%@q-!1/3~!1/3~!1/3~!1/3\GHeQGIeQ!2?c0Q]QBRQGLQ!2?E~!2?E^!#JsE!#J,D!2>U,!#GN~!#GN62>!#GN0!#FU]!#FHG6hf5!#FH~!#FHp!1aa~!1aa~!1aa~!1aaiQ1C!s%B!#DiO!#C~D!%Ts-!#>d~!#>dYQlQQ;Q!#<?~Q!#:b~!#:b~!#:b~!#:bpQeQGReQ!2=a1SQBRQGUQ!2=C~!2=C[!z[3!#^Q95!#^?5QD!#seF!2<@D!#N-D!32O,!~^;!#ew+!#\d+!#ewq!#;}'3!#\M9QQf6O2!#f>-f4!#\6A!~A@!$Pg,e!2=e'!#<>02IfF!#<>$!#<9%!#f--!#<9~!#<9R!2={~!2={~!2={~!2={iQ1!#9SB!#[[:QfQ!2zf-Qp!#Zo&!s/\!$GQB!#=_e!2<qD!&-zg!&-6N!#W$+!#??~!#??[!%m4-9!&#l$!%m4+Q!&#H$!%/q$!#UB<!#U?~!#U?x!2=IVK!wp$!#AX~!#AX~!#AX~!#AXiaeQGbeQ!2;g-!1[s&GqQGuQ!1X:-GxQ!1Vi6G{!0L~%!1Q0$Q!1M:$!0Ib~!0IbU!#B6I!$dV,!#ya,DAO4SQq!#6&BH!,yKC!$VwD!#f[9F4QPFO7SQ!#jL+HD!#e9$s!#B7[!v12HFQQ6Q2Qf6Q!%P|$t!$^x$!4q=$SQu!%=K$Ps!#Aw2SQv!#AtF!#vi-TO2SQw!#At%U!#At$TQ!1LF/fQp+06DO8SQ!~5%!#A{~!#A{WpB!0M3;HMeQHNeQ!1J56HQQHTQ!1F^-!1E:6HZQ!1@f'!1@@,!1=M~!1=MZ!|jC!|HF!%2|e!|%/f!|%%y!|%liQQ6Q!{w%!{n'=!7C{3SQz!{nJ!{a7p,1S!{\0!%fS-!{\~!{\ooeQHpeQ!1:I6HsQHvQ!17[-!1676H}Q!11]'!117%!1-D~!1-D[!{Ye!0\2,!#7ilI<Q!#72HQ!#6R~!#6RyI?eQI@eQ!1'+6ICQIFQ!1#7-!0}k6IJQILQ!0x<$!0wn%!0t5~!0t5[!ytfY!ytw[!yt~!yt~!ytI\eQI]eQ!0qL6I`QIbQ!0o;BIdQ!0m1'!0lc+!0ip~!0ip[!#4mpy!#4mn!#<1GQ!#;c~!#;cyImeQIneQ!0hZBQ!0hQ3!0hF-Q!-8U$!0hFB!0gM0SQ|O4SQ}eQQ}Q!-:C'!0ae4!s85!0aX'!0a4'!0`m'!0`N4!0`/'!0_c'!0_D'!0^}'!0^^'!0^?4!0]s'!0]T-J@O3SQ~O3SR0O3SR1O3SR2O3SR3O3SR4O3SR5O3SR6O3SR7O3SR8O3SR9O3SR:O3SR;O3SR<O3SR=O3SR>O3SR?O3SR@!0QL2R?Q!0Qp1R>!sJ4=!0Qp2R<Q!0K11R;!/D,2!0J:,!/D,XK5QK7QK8QK9QK:QK;QK<QK=QK>Q!0B@1!/AVW!}<0!s%D!#cE2!&w'6!0>h0RA!s[3!9P04!'u='!$@i':Q!0?^%!sq0B!sq&!s/,A!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!$~]~!$~]L!s$~!s$HSRC!$t_8!s+-:\!%Se-!0?[CKQf?!sI-!s22!sx%^!s=/O!0?XAa!9LH/!sv/!+Id'`!sv1!0?U=?O2!tm<!%j8+SRD!$ReY!0>}E@Q!0>8%R!#^<C!/Vcf!08c}KaQKu!uA%!$kcC!06lD!&-z\:g!0&}$!&-zP!06ED!04iD!03ND!01oD!00TD!0/9D!0-dD!0-+D!0,W[Kt!wkAA]Q4jQ!;oq'!$W4,!0'<8O8SRG!s,%H!#~,~!#~,,!+I{/i3w5__x1!t'$3w!sA$!+J2Z!0'>'@Q!0%u,RI!/2Y0H!/}R0K|f@O2SRJ!&m3'RK!0%t'QLB!sn,L!-je/?!'$K'L3fAO2SRM!$#g'!se%D>fE!sd,N!/3<+A!s\$6fBO2SRO!s\+!t%%<z!&1c1!%T;$L8!+KW,!+K4-PJ!0$w&L9!+KM0X!s?+;fB!s?-L=f!B%P&JfE!+Kf$!+K>/PL!sG0=5!+K'+!sG%!'d/$DfCO2SRPfCO2!sx1^O2QR!5Z+-D!'&/4L?Q?!1]\&JQ?Z!0&01?!+Ll'AO!0&0o!wV'!A>:/SRR!sV>!$+If!+Ja33w!#Z#$!s+$8f0Q!0%p`!#ot%!0%z<fMp!0%|TRSR!+JJ-!-qN~!-qNH!0%F:R:Q!/|@1R9!/xz04QR8!/y42R7Q!/s~1R6!/s~sLOQLQQLRQLSQLTQLUQLVQLWQLXQ!/qOfQ1!#5vN!#EY,!#BUD!#Aj~!#Aj+!/pK,!#9y~!#9y<p!#9pgRIQRKQ!#8s32>O2Q!#8i,!#3o~!#3oFQ!~/~!~/X!/om9R5Q!/j_1R4Q!/eQ1R3Q!/`C1R2!/\i0:QR1!/\{2R0!/3/3!/\1-!/3/VL{QL}QL~QM0QM1QM2QM3QM4QM5Q!/Vv1!/0vWQ!zGQ!~Aq!/0vf!/R?D!#LBD!/QF,!#F/$!#31~!#31~CQ!#Eh1<|!#A2,!#E^+!#3R2=!#EG$!#3R-!#E&,?Q!#Dx,RQ!#3k=!#3w~!#3w~!#3wi!/P_:Q~Q!/MS2@QMJQ!/,KJQ!/,>7R@O3SRTO3SRUeQRUQ4sQMUQRT!/,6&!-L|3\Q3!-{C,!/#3/!/#$0!-~u0!-{{1b!s40!-~O/!-~D>!-~90!-~-0!-}{0!-}p>MiQ!-|~@SRV!-WZ/MmQQ|O5O7Q!vI%WdQRWQ!-z;4\QRV!sY&Q|p+06?Q!-x%;QMqQ!-wtK!-wl'!-wd'!-w\'!-wT'!-wL'!-wD5T!sA'~Q!-t#=RXQN0QMZQ!-fq4O!-fqH!-ex0Q3!-dN3O!-c&+!-dT7!sF/!-dC6!sF/!-d26!sF/!-cy6!sF$!-cq6QN3QN;O9SRYQQA!|8&4sQ!-^73!sF$O4SRZ!-^7&Q!-^22!xu$!yV/NA!yV$SR[Q!-^#+RZ!-^#$Q!-Z=5RTQ!-W17!t$$R[!-W16QNLQNJQNMQRYO1SR\!-W#7QNOQNPQR\O2O!-Vk%R]Q!-VT3Q!-VO0RY!,k}1!-V57QNU!tJ&^!,~''!-V'$QNX!s@&_O!-8/-O!-U~;NZQ!u80R]Q!-RyB!ts5!-R_7!tk-!-R_%!tc:!-#|;!-RE2N^!,XA&!-Ol:N`!uD5!-LgA!uD5!-LM7!uD-!-LM%!uD4!tR'cQR\!-I_,R]Q!-IBB!tR5!-I$7!tR-!-I$%!tR2!vh=!-Hf1Nk!vh+!-E+3NmQR\!-C;,R]Q!-Bv?No!u66!-?n7!u6-!-?n%!u64!t@+!-?Q>Nr!t@6!-<I7!t@-!-<I%!t@0!vN=!-</1Nu!vN+!-8V3R]Q!-8B?Ny!t|6!-5:7!t|-!-5:%!t|2!-5:/N{!s~6!-227!s~-!-22%!s~-!uz=!-1p1!sX,!--6<O5!tb5!-+'5O7!tb-!-%=&!tb0!sf/!,}4-O9QO!-_]$O4SR`!,}eD!,{d10!t2:!,{J1O!-R-$!,xM0R`QOEQ!,w==!,v{1OL!sk+!,t-<!,sl2ON!w++!,q79!,gt2OV!t5/cf0QOWQ!,m{COY!t6+!,mR9!,m82O\!sX+!,ibMO_!s\+!,gX-Q!,gS1!,d,$RX!,e]-QOjQ!,eK&OlpB!,dnERX!,dn-QOmQ!,d\&!,d+'!,cR+!s7$!,cK/!s2$!,cC%p!,c;Gp!,c4Gp!,c-g!tl$!u~%m!s+$n!s+$!uO%p!s+$q!s+$!u>%!,b]$ti3x3Hn!,bB$xf0O1n10213d12001021113l1112!$j2$!$B+$0!->#F!@&D%6!@&D;62p+061p+06!@&DM6!@&DCei3y3Z!3cZ%yi3z3Z!#UA$3zi3{3Z!$m[%{i3|3C!4^B%|i3}3C!s@&}i3~4C40!vR%~i403MZ!vq$40i412T!sZ$41i423_H9pB0142i434HGRm!s4$3i443_H8!s3$4!wy7!xG/i453_H7!sS$5!sSE63_H6!sS$6!sSE73_H5!sS$7!sSC!sF+0!ss;83_H4!ss$8!sSE93_H3!sS$9!sSE:3_H!x/$4:!sSE;3_H1!sS$;!uwE<3_H!s3$4<!sSE=2_H!sR$=!sR?!~i%014<i4>4HRZ'!s4$>!u0C!t$110!t$9i4?4Wlb!}U$4?i4@4L22!w<%@i4A4L21!xl%A!#37Bi4B4L20!zD%B!sTEC4L2!s4%4C!sTED4L19!wz%D!sTEE4L18!u<%E!sTEF4L17!u\%F!sTEG4L16!u\%G!sTEH4L16!u\%H!y$EI4L12!sT%I!sTEJ4L1!<Wb$4J!tXEK4L10!v2%K!sTEL3L9!v1%L!sS?!yY%M5HSPL!s5$4M!s[$5i4N3Hol!s3$Ni4O3Hao!s3$O!zvCi4P4Eout!sT$P!sTEQ3Ein!sS$Q!vQER2Lh!sR$R!sRES2Lp!sR$S!sRET2Lw!sR$T!sRC!sL$6!uMC!sL$7!sLH8!sLH9!sLH:!u4H;!sLH!#5WC!t`H!#4oEU3A5!#;j$Ui4V3A!#<S$4Vi4W3A!4so$4Wi4X3A0!s@%Xi4Y3A0!s@%Yi4Z3A01!s3$Z!u|%i4[3SST!s3$[!xkE\3SPB!sS$\!v^~!v^4!v>1!tm=]3SSS!sS$]!sSE^3RTC!sS$^!sS?!w@%_4B47p!vX$_i4`4B47z!s4$`i4a4B47S!s4$a!sv$9i4b3AS!#3[$b!xkCi4c3AS!#?2$c!zzR0!wB~!wB&i4d3AS!#>U$d!woe!vm%e3HFK!vP$ei4f3HHI!s3$fi4g3Hfl!s3$gi4h3HKF!s3$hi4i3HIN!t/$ii4j4HOU!zu%j!w#Ek5Hstr!#Dq$k!ugEl3H!{L&l!sSEm3HHD!sS$m!sSEn3HPV!sS$n!sSEo2HW!sR$o!sREp2H!{_%p!sREq3Hs!#8=$q!wpC!sL$!#<8$5i4r2MF!s2$r!xvH6!sLH7!sLH8!sLC!xsC!sl$!#8iR!yg<s2Zs!sR$s!sxH!#5]~!#5]/!wz+9i4t2MP!s2$t!y%Eu2M!yU%u!tRH!#<'~!#<'3!ulE!u:%v3Hsc!sS$v!sS'!#CN<w3HS!#M[$wi4x3HR!#;V$x!xiEy2H!~z%y!t4+!#=F;z4Hto!#Ce$zi4{4Hpo!#6G${i4|4Hpo!s|$4|i4}3Hav!s3$}i4~3Hpd!s3$~i504HlenpB0150i513P19!s3$1i523P!$%<$52i532P!s?%3i543P!$&]$54i553P22!s3$5i563P2!tQ$56i573P18!s3$7i583P!#H^$58i592P!sY%9i5:3C56!s3$:i5;3C4!sY%;i5<3C4!sY%<i5=4HSPL!s4$=i5>3HAF!s3$>i5?3HDI!s3$?i5@3!uE'@i5A1X!s1$Ai5B2M!sr%Bi5C2m!ts%Ci5D4reg!|{$5Do").
Qed.

(** * The frame cells across changes confined away from deflate()'s frame *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis HK96 : FR + 96 + 4096 <= K.
Local Abbreviation HEAP := (AHEAPa L RNG st LB).

Lemma top_cellN : forall F m M, agree_out F m M -> (forall x, in_franges F x -> ~ (SP <= x < sp)) ->
  forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v.
Proof. pose proof HATOP as HATOP_keep; clear HATOP_keep.
  intros F m M Hag HFx a w v Ha0 Ha1 Hc. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  apply (cell_agree_out s6a_segs F m M a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. apply (HFx x Hin). lia.
Qed.

Lemma frame_cellsN : forall m M (regs0 : bvmap 5 word),
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v) ->
  FRMSD sp m regs0 -> SPLD S p flush sp m -> FRMSD sp M regs0 /\ SPLD S p flush sp M.
Proof.
  intros m M regs0 T HFR HSPL. unfold FRMSD, SPLD, DEFL_FR6a in *.
  destruct HFR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
  destruct HSPL as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13).
  split; repeat split; (apply T; [lia | lia | assumption]).
Qed.

Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(** * NAME's inline flush_pending, the instance of DeflIfpA.ifp_stmtA at +0x1784 -> +0x18b0: s7 = &strm->state,
    s5 = the shadow base, s1 = &strm->avail_out at entry, and the stage's frame-cell fact FC (holding the two total_out
    spills); s4 = s, s2 = &s->pending, s11 its shadow byte, a3 = strm and FC again at the join. zlib 1.4 (       
              , a14.dis +0x178c .. +0x18b4): +0x178c -> +0x18b8; s7 = &strm->state and s2 = the shadow base at entry
    (&strm->avail_out and &strm->next_out are read from SP + 208 / 144), FC holds NAME's three spills SP + 40
    (sh(&strm->total_out)), SP + 48 (&strm->total_out) and SP + 56 (&s->pending_buf); s4 = s, s1 = &s->pending, s11
    its shadow byte, a3 = strm, SPLD144 and FC again at the join; s8 and s10 (NAME's) are kept; s5 = S + 16 at entry
    and at the join (the copy after the join reads it at +0x196c; mmap-port       ): the memcpy path reloads it from
    SP + 56, the len = 0 path keeps it *)
Variable FC : (word -> option byte) -> Prop.
Hypothesis HFCk : forall m M,
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v) -> FC m -> FC M.
Hypothesis HFCc : forall m, FC m ->
  cell s6a_segs m (SP + 40) 8 ((strm + 40) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 48) 8 (strm + 40)
  /\ cell s6a_segs m (SP + 56) 8 (S + 16).

Definition NAME_PRE (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  getr regs 23 = zw (strm + 56) /\ getr regs 18 = zw 2147450880 /\ getr regs 21 = zw (S + 16) /\ SPLD144 p sp m /\ FC m.
Definition NAME_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 25; 27; 28; 29; 30; 31]%bv.
Definition NAME_OUT (regs R : bvmap 5 word) (M : word -> option byte) : Prop :=
  getr R 20 = zw S /\ getr R 9 = zw (S + 40) /\ getr R 27 = zw ((S + 40) / 2 ^ 3 + 2147450880)
  /\ getr R 21 = zw (S + 16) /\ getr R 13 = zw strm /\ SPLD144 p sp M /\ FC M.

Theorem ifp_nameA : DeflIfpA.ifp_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB
  ((waddr! (AddrA.f_deflate + 0x178c)) : word) ((waddr! (AddrA.f_deflate + 0x18b8)) : word) NAME_PRE NAME_CLOB NAME_OUT.
Proof.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL HHP P2 (P23 & P18 & P21 & H144 & HFC)
         (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs. pose proof HK96 as HK96'.
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK, HKF, HK96'.
  (* s = strm->state, to the _tr_flush_bits call *)
  destruct (DflA6a_V.fnaA ROM mem S p zp ds flush ra sp RNG K HA HF regs m1 m Y HDI HAF P23 P2)
    as (R1 & Hms1 & A10 & A20 & A1 & Hfr1).
  (* _tr_flush_bits *)
  destruct (call_bits6aF ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF TFBITS R1 m1 m Y
              ((waddr! (AddrA.f_deflate + 0x1798)) : word) SP
              HDI HAF ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) ltac:(unfold FB_FRAME6a, DEFL_FR6a; lia) A10 A1
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact P2))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hfr2 & Hag2).
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
  assert (T2 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M2 a w v).
  { apply (top_cellN _ _ _ Hag2). unfold Fbits6a, FB_FRAME6a, ds6_SIZE, DEFL_FR6a in *.
    intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia. }
  destruct (frame_cellsN m M2 regs0 T2 HFR HSPL) as (HFR2 & HSPL2).
  pose proof (HFCk m M2 T2 HFC) as HFC2.
  assert (H1442 : SPLD144 p sp M2).
  { unfold SPLD144 in *. apply T2; [unfold DEFL_FR6a; lia | cbn; unfold DEFL_FR6a; lia | exact H144]. }
  set (X1 := tr_flush_bits Y) in *.
  pose proof (FlushPendF6a.fp_len_equa X1 ltac:(lia) ltac:(lia)) as (_ & Gfl1 & Gfl2).
  (* the return, to the __asan_memcpy call or the join *)
  destruct (DflA6a_V.fncA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 X1 HDI2 HAF2 HSPL2 H1442
              ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20)
              ltac:(rewrite (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); exact P18)
              ltac:(rewrite (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact P2)
              ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & B9 & B27 & B13 & B25 & Bnz & Bz & Hfr3).
  pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                _ _ _ _ _ HHP HDI HDI2) as HHP2.
  assert (K20 : getr R3 20 = zw S) by (rewrite (Hfr3 20%bv eq_refl), (Hfr2 20%bv eq_refl); exact A20).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold DflA6a_V.fnc_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - (* nothing to copy *)
    exists R3, M2, m1. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [apply agree_out_refl|]. split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HFR2|].
    split; [exact HSPL2|]. split; [exact HHP2|].
    split; [unfold NAME_CLOB; reg_frame|].
    unfold NAME_OUT. split; [exact K20|]. split; [exact B9|]. split; [exact B27|].
    split; [rewrite (Bz (proj1 (Z.eqb_eq _ _) Efl)), (Hfr2 21%bv eq_refl), (Hfr1 21%bv eq_refl); exact P21|].
    split; [exact B13|].
    split; [exact H1442 | exact HFC2].
  - apply Z.eqb_neq in Efl.
    destruct (Bnz Efl) as (B10 & B11 & B12 & B22 & B19 & B21 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    (* __asan_memcpy(next_out, pending_out, len) *)
    destruct (call_amc6aF ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF AMEMCPY R3 m1 M2 X1 n
                ((waddr! (AddrA.f_deflate + 0x1814)) : word) SP
                HDI2 HAF2 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DEFL_FR6a; lia) B1
                ltac:(rewrite (Hfr3 2%bv eq_refl), (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact P2) B10 B11 B12)
      as (R4 & M3' & Hms4 & Hag4 & C10 & C2 & Hfr4 & HGR4).
    set (olen := Z.of_nat (length (cs_out_rev (ds_strm X1)))) in *.
    set (bs := fbytes (arr_get (ds_pending_buf X1)) (ds_pending_out X1) n) in *.
    set (M3o := wbytes M2 (zw (OUTB + olen)) bs) in *.
    assert (LB0 : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC2) & _).
    pose proof HC2 as (_ & _ & _ & _ & Eout & Hao & Hol).
    apartF 0%nat 7%nat A07. apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16.
    assert (HDI3o : DI M3o M3o X1).
    { apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 bs HDI2). lia. }
    assert (HAF3o : AF M3o).
    { apply (AF_wbytes_out _ _ _ _ _ _ _ _ _ _ _ HA M2 (OUTB + olen) bs HAF2); lia. }
    assert (WIN : forall x, in_franges [(SP - AM_STK, AM_STK)] x -> sp - K <= x < sp - FR)
      by (intros x [Hx|[]]; unfold AM_STK, DEFL_FR6a in *; lia).
    assert (HG3 : forall x, M3o x <> None -> M3' x <> None).
    { intros x Hx. destruct (in_franges_dec [(SP - AM_STK, AM_STK)] (bv_unsigned x)) as [Hin|Hout].
      - apply HGR4. subst M3o. cbn in Hin. unfold AM_STK in Hin.
        rewrite (wbytes_inside M2 (OUTB + olen) bs x) in Hx; [exact Hx | lia | lia | lia].
      - rewrite (Hag4 x Hout). exact Hx. }
    assert (HDI3' : DI M3o M3' X1).
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA M3o M3o M3' X1 _ HDI3o Hag4 WIN); [| exact HG3].
      pose proof HDI3o as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
      intros x [Hin|[]]. apply MF3. unfold AM_STK in Hin. lia. }
    assert (HAF3' : AF M3').
    { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm X1) M3o M3' HAF3o Hag4); [| lia].
      intros x Hx. specialize (WIN x Hx). unfold DeflKit6a.GDo. cbn [in_franges]. left. lia. }
    (* the frame cells across memcpy: it writes below SP and in the output buffer *)
    assert (T3 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M2 a w v -> cell s6a_segs M3' a w v).
    { intros a w v Ha0 Ha1 Hc.
      apply (top_cellN _ _ _ Hag4); [intros x [Hx|[]]; cbn in Hx; unfold AM_STK in Hx; lia | lia | lia |].
      subst M3o. apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia]. }
    destruct (frame_cellsN M2 M3' regs0 T3 HFR2 HSPL2) as (HFR3' & HSPL3').
    pose proof (HFCk M2 M3' T3 HFC2) as HFC3.
    destruct (HFCc M3' HFC3) as (C40 & C48 & C56).
    (* the copy's tail *)
    destruct (fndA R4 M3o M3' X1 (Z.of_nat n) HDI3' HAF3' HSPL3' C40 C48 C56 C2
                ltac:(rewrite (Hfr4 20%bv eq_refl); exact K20)
                ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl);
                      exact P18)
                ltac:(rewrite (Hfr4 21%bv eq_refl); exact B21) ltac:(rewrite (Hfr4 22%bv eq_refl); exact B22)
                ltac:(rewrite (Hfr4 25%bv eq_refl); exact B25) ltac:(rewrite (Hfr4 9%bv eq_refl); exact B9)
                ltac:(rewrite (Hfr4 27%bv eq_refl); exact B27) ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & E13 & E21 & Hfr5).
    (* the final memory: fp_finish's tower over memcpy's write, carried across the window and reordered *)
    pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
    cbv zeta in HD6.
    set (TU := fun B : word -> option byte =>
      wbytes (wbytes (wbytes (wbytes (wbytes B (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + Z.of_nat n)))
                (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X1) - Z.of_nat n)))
                (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X1) + Z.of_nat n)))
                (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X1 + Z.of_nat n)))
                (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X1 - Z.of_nat n))).
    set (TC := fun B : word -> option byte =>
      if ds_pending X1 - Z.of_nat n =? 0 then wbytes B (zw (S + 32)) (Z_to_le_bytes 8 PB) else B).
    assert (HD6' : DI m1 (TC (TU M3o)) (fp_tail X1 (Z.of_nat n))) by exact HD6.
    assert (AGU : agree_out [(SP - AM_STK, AM_STK)] (TC (TU M3o)) (TC (TU M3'))).
    { unfold TC, TU. destruct (_ =? 0); repeat apply FlushPendF6a.agree_out_wbytes2; exact Hag4. }
    assert (GRU : forall x, TC (TU M3o) x <> None -> TC (TU M3') x <> None).
    { unfold TC, TU. destruct (_ =? 0); repeat apply FlushPendF6a.grows_wbytes2; exact HG3. }
    assert (MFU : forall x : word, in_franges [(SP - AM_STK, AM_STK)] (bv_unsigned x) -> TC (TU M3o) x <> None).
    { pose proof HD6' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MFu & _) & _) & _).
      intros x [Hin|[]]. apply MFu. unfold AM_STK in Hin. lia. }
    pose proof (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 _ _ _ _ HD6' AGU WIN MFU GRU) as HDu.
    assert (EQT : forall x, fn_tower M3' X1 (Z.of_nat n) x = TC (TU M3') x).
    { intros x. unfold fn_tower, TC, TU. cbv zeta. fold olen.
      destruct (_ =? 0).
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_local.
        apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia. }
    pose proof (FlushPendF6a.DI_ext6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 _ _ _ HDu EQT) as HDI5.
    assert (AGT : agree_out [(strm, 112); (S, 5968)] M3' (fn_tower M3' X1 (Z.of_nat n))).
    { unfold fn_tower. cbv zeta. destruct (_ =? 0);
        repeat (apply agree_out_wbytes;
                [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn;
                    first [ apply sub_franges_here; lia | apply sub_franges_later; apply sub_franges_here; lia ] ]);
        apply agree_out_refl. }
    assert (HAF5 : AF (fn_tower M3' X1 (Z.of_nat n))).
    { pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).
      unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in AS1, AS6.
      apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ M3' _ HAF3' AGT).
      - intros x [Hx|[Hx|[]]]; unfold SHB, HIGHMEM_LO; lia.
      - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. cbn [in_franges].
        destruct Hx as [Hx|[Hx|[]]]; [do 6 right; left | right; left]; unfold ds6_SIZE, zsl_SIZE; lia. }
    assert (T5 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp ->
                 cell s6a_segs M3' a w v -> cell s6a_segs (fn_tower M3' X1 (Z.of_nat n)) a w v).
    { apply (top_cellN _ _ _ AGT). intros x [Hx|[Hx|[]]]; cbn in Hx; lia. }
    destruct (frame_cellsN _ _ regs0 T5 HFR3' HSPL3') as (HFR5 & HSPL5).
    pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                  _ _ _ _ _ HHP HDI HDI5) as HHP5.
    exists R5, (fn_tower M3' X1 (Z.of_nat n)), m1. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [apply agree_out_refl|]. split; [exact HDI5|]. split; [exact HAF5|]. split; [exact HFR5|].
    split; [exact HSPL5|]. split; [exact HHP5|].
    split; [unfold NAME_CLOB; reg_frame|].
    unfold NAME_OUT.
    split; [rewrite (Hfr5 20%bv eq_refl), (Hfr4 20%bv eq_refl); exact K20|].
    split; [rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact B9|].
    split; [rewrite (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); exact B27|].
    split; [exact E21|].
    split; [exact E13|].
    split; [unfold SPLD144 in *; apply T5; [unfold DEFL_FR6a; lia | cbn; unfold DEFL_FR6a; lia |];
            apply T3; [unfold DEFL_FR6a; lia | cbn; unfold DEFL_FR6a; lia | exact H1442]|].
    exact (HFCk M3' _ T5 HFC3).
Qed.

End Walk.
End FXG.
