(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* zlib 1.4 re-walk by s6            (frame 336,        's DeflStgA         , mmap-port's DnmA6a_6         ); was reloc14                                  *)
(*                    (ASan deflate() header stages, footprint form;           item 2a): COMMENT's inline flush_pending as one piece, the instance of DeflIfpA.ifp_stmtA r1 at +0x1c28 -> +0x1d58: DflA6a_X's fcaA, _tr_flush_bits, fccA, __asan_memcpy and __asan_memcpy's return to the join (fcdA), against the model's flush_pending. The copy writes no frame cell, so the instance carries any frame-cell fact FC the stage needs (a Section predicate kept by every change that keeps the frame's cells, and holding COMMENT's spills at SP + 40 / 48 / 56). Kit: DflA6a_1's (                 ). *)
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
Ltac2 kr_t_DflA6a_Y () := KReplay.lz_vm "#%-OC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF!szi!ty+4SPLDC9!sxT2E16MemRel4cell!tbg6Segs6a8s6a_segsC56Stdlib6ZArith6BinInt1Z3add!sC=sub!||>Z!|2/!{B23nat!sEC1!tG=div!vgY8DSLayout6p_strm!t1=pow!}P25Logic2eq00C8!}HUPropExec4getrK!~vD1K!tL74True01C!se@4BvWf!v>Y:SymEx2Expr2z!uw93and00!vW<2lt!y&@!xD=2leC!#5@q:ds_pending!t%s<cs_avail_out!t's7ds!z]%!s~r>!v-,!u,$!{d<mul!tJwlit_bufsize!wVwtota!wV%!{cX7BitsLib2BR!#;;qFd!swrRZ!v^s9ds_window!{3wprev!s~whead!v$x_!zbxds_hash!t'$!#9T9x00I!z|U4LibA5ExecF7mstepsF!#:Damkst!#?Qm7s6a_romC>!sye8DflA6a_Y3FXG4Walk8fc_tower!#Gs;4bool00!~wY9!#;\$Tac6reg_in!#@G;4lis!#@g>!sF%1K!tuA2!#4n`6BR!#5[\!#AX';dsl_scalars!sqb:dsl_arrays!|af9TreeM!s0$tree_len!toc9dsl_pendA!#Hn_9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#>q'bufC!#DA7notK!#Q}B2!v2`5cell!xUc8p!#;%l6ZIface7arr_len!sxrget!#LOdpre!#M=ehea!zI[Z!#3Q&z!#3Qc!sq'9zsl_inpu!#:;g<DeflBlkApi6a:zsl_outA!#UNh!#C4+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_fact!yfc6zp!#Lx?6of_natC!#54;length!#Qoscs_out_!}x]!uW'5zp_in!tns8cs!}<m!xH,5dsh_K!szq9dsh_flush!#aXq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twwfr!s|r!}<&s_amem!u{k8amem_rng!{\V3D6S3DS68ds6!#A/^!|H'8z!#Aw%I!#_p<0I4!#3?%9micromega:ZM!s1';!#3T$!tJ$!#lX=!#J4$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_soundK!#jZ:!#RZB1!t:A=!t:0!sR6!{z&4f!ze5!tS&or!|yB3!sD@!vpF5!#s>gRtCellsA9rt_c!s0$!#6dcShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!#;M14rwin!#@@p8apart_ij!{E6;ZifyClasses;rew_iff_rev!#TF2Peano2lt!siB5mkrel!#7u;3nat!#rJ44Znat5Nat2Z6inj_lt!#4ZH5!#=#X:FillWinMem5!v8$!ub,5Lists7ListDef3nth!#:8<prod!#a7W3D6S@!#M<,_free:zr_!#A7%K!tAA1!#Uql3arr!u7_Slow6_1!u7$6wf_lbs!zxr!#]P$_i!#MF;3fst!wJk3ZRF!t7=snd!#{m@;bv_unsigne!#qUg4DS6a<ds6a!#yj'!s|k@!s|/_o!#N5h!t$6buf!#G[a=zsl!#{^,!ssa<zsl_next!srf!tg$!#xo+!#UF:8eqb_spec!#3O;7reflect!$%:=3eqb!#q3U7CatExec6wbytes!$:S:?!s<26BvBase=Z_to_le_!sc$K!#5z96Forall02I!vmX6!#op$8sidecond!#p`Z!sn+c_deno!xKZ!#qN+3mkE!~i=app!t/c6NoVa!#hOZ!sm,2F!#t1c3F0'K!x'i5!snY!$2C,4e!#L=$!t^i3!sn`6!#<~$01!uLj3!snj:!snj1!w+j1K!$G4?5Instr;branch_!sXZ2!{Lc=symex_read_le!#s|78eq_ind_r!#ETH!$9/<6modulo!sF<9mod_small!#GtA9and_morph!sOB6eq_if!#vK88!#IH$f!t;C6mkapp2!sLB3in!#Je68ZifyInst7Inj_Z_Z!#JFDapp!#J#=9is_nonneg!sp69SatDivModCZ_div!sP&!sW'!w>;>pow_pos!sNC:pow!sJ&K!#V;?!#_u/2!yMD5Psatz!#\x7!sO82!tLN!#VDE4!$16^3rdnC!#3~b2ed!#}mC1!#@5Rbytes_le_to_Z!xB<7div_mo!$J[<=mod!y3$boun!sMBneg!sM25!{l%PreOmega1Z;div_0_r_ext!sL>mod!sL'!y+K5!sOK7!sOK4!yR>3Pol!$W#>1Z!#d@G7!#^y75False!$U%i!#\,$Sym<sh_!#X@$sub!t%q6sh0_rd!#G3B1!#FC_9scs!#FDh=!t^%_of_rev!#dq73and!t~[!t7,7pins_okI!#@$h0!#3pdvv!uJc8vb_go!#Hre8f!soj7rg!so$I!#FTf!#N#`7flat_ok!sk`6sok_ok!#8?J>Riscv!sE+8store!tR\!vu,>!#DI$!su'!#4X2!#d$%e!#c>Ee!#A+A7!#e7%!#Dh<to_na!~Vd8!y?&!z0W!$I0,6acc_in!ska<rng_acc_litZ!$H<x3FRz!t$|s!t$|f!t$y4FRzd!t%|s!$<jY7!z[%F7accs!}k\!sl'8run_accs!#Qy_3cfg01!#6L_5aview!$O-d;entry!$og$!v9a<symexF!#{|%!uR_9sym!$qI%!vCa6s!uT$00K!slg!#Z,j4!snj<I!w'j!#=$`3run!$v7=N00!#n|@5bv_eq!#>S`regs!#>Sd_reg!#Abdchang!$QkZ!sn-sr_pi!$U#Z!#3+&sr_id!v5ainv!vyc4s_pc!sh`9mem!#Ka^!v-+_logC!}6c6szwrap!#^476!#`[$!#Oef<FlushPendF6a>!#ow&_sx32a!$3]9x01!#bA;tra!yeb6s!$T?]!{A,:!$ar$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_X. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflIfpA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a.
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
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FCD" g; fail end.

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

(** * __asan_memcpy's return (+0x1cb4): the five field stores (and pending_out again when the buffer empties), with
    a3 = strm back from the frame, to the join +0x1d58 *)
Definition fc_tower (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

Lemma fcdA : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> SPLD S p flush sp M0 ->
  cell s6a_segs M0 (SP + 40) 8 ((strm + 40) / 2 ^ 3 + 2147450880) -> cell s6a_segs M0 (SP + 48) 8 (strm + 40) ->
  getr regs 2 = zw SP -> getr regs 20 = zw S -> getr regs 18 = zw 2147450880 ->
  getr regs 27 = zw (strm + 24) -> getr regs 22 = zw (S + 32) -> getr regs 25 = zw len ->
  getr regs 9 = zw (S + 40) -> getr regs 26 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 19 = zw ((S + 32) / 2 ^ 3 + 2147450880) ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1cac)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate + 0x1d4c)) : word) (fc_tower M0 X len) s6a_rom)
    /\ getr R 13 = zw strm
    /\ (forall r : reg, reg_in r [10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  (* zlib 1.4: the shadow base is s2 (x18), &strm->next_out s11 (x27), &s->pending_out s6 (x22), len s9 (x25),
     &s->pending s1 (x9); &strm->adler stays in s5 (no reload from the frame) *)
  ltac2:(KReplay.run1z (kr_t_DflA6a_Y ()) [] "#E+Mp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007=S1Ef3f2f1O<g008TS1F!sY>Q1Ef3O8g009hS1G!sP,5flush!sN$f4O5g00;:S1Hg00<<S1If5g00=PS1Jg00=mS1K!sQ$g00>JS1L!vI11!s+$!vt$MO1S1NO1!uu%O!s,%PO2S1QQ!s],!sL$RO1S1SO1S1TO2S1Ug00>hS1VQ!s%7g00?GS1W!sw%XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^Q!u+$?fS1_!s1%@CS1`p,1pO1Q!t<%ag00AIS1b!td'!x]&c!s6$1!s6+dO2S1eO2S1fQ!um3!s%D1!s%O!t?&gO1S1hO1S1iO1S1j!vi%!s$MS1k!s,%lO2S1mO5Q1HQ1If6Q1JQ!wK0!tr+!tH&nO1S1oO1S1pO1S1qO1S1rO2S1sQ1^Q1a!y;$AfS1t!{V%B@S1uf9g00CAS1vQ15Q1cg00CdS1wg00D@S1x!s<%O2dO3O2g00DcS1yQ1QO1S1zO3Q!ss$Q1uf:Q!si&LQ!y0%{Q1wQ!sg&{!sg&Q1yp,1SO1!s`/;!s`-!uG%!}j$|O1S1}O1S1~!sp-~!sp,Q1lO1S20!sr/<!sr-!w]%nO1S21O1S22O1S23!sr,23!sr/JQ!yx,LQ!va$24O2S25O1S26!t3/=!u#44O1S27O1S28O1S29!t3-9!t30p,1S!s^$:O1S2:O2S2;O1S2<!t-/>!u;1oO1S2=O1S2>!s~->!s~,f:!vo1?!sf-|O1S2?!s^-?!t^6TO2S2@O1S2A!sn/@!u^0!vc%BO1S2C!sv-C!vc2_Q2@Q!}$$2DQ!{'$2EO1S2F!t$/A!uX1!ts$GO1S2H!t$-H!t$5;!t$&I!t$&JO1S2KO3g00EgS2Lg00FBS2Mg00F^S2Nf>O2S2Og00G<S2Pf>g00GXS2Qf?O1O2O2Q2MQ2Qf@O1Q1bQ!#3D%iO1S2RO2S2SO2Q2LQ2Pf@g00I3S2Tg00JPS2UfA!}+$2V!sk&V!sg&!xC%W!t'%PQ2Ng00KhS2XfBO1!s:%1JQ2XfCO1fB!|b$MGS2Yg00MdS2Zp,2ds!zC&!yh$[O2S2\!tW'!sw%OCS2]Q2UfD!tS%^!tS&^!u<-!yn$_O2S2`O2O2fCQ!#:FKQ1EfGfFfEO<Q!vs$P`S2aQ1I!#6A61!s+1!s//1Q2=!#52/2b!s,%cO!#5L22d!t&:1Q!sT7e!tX=!s/$!t7%!s^5fg00Qa!uq>O6S2g!v?1Q2\fGfFO;!v&%S2S2h!vgNHfGg00TCS2ifFO1g00U]S2j!s2&W5S2kfFO1Q2UfFO1O?Q2L!|7$Cg00XMS2l!sD%l!y/&O3!sG/YgS2m!sG%m!sG,!sD$Q2Z!s?%!yi'O3O2O2!z0$[DS2nQ1>Q1>!uK%[^S2oQ1Ip,3RNGg00\fS2pp,2fxfK!}c$<!w841!w80!xv0!s%$2G!w:%q!wG/r!w\7sQ1wO3S2tfIg00]gS2uO5Q!tN'0!tN=!y9+!s}8v!s}&wg00_:S2xfIfHfGO3Q2uO5O4!vg'=Q1u!t4&5Q1LQ21O1!sa&y!#4,%!#8i%O1S2zO3S2{Q16Q15O1S2|Q1tg00`YS2}g00a9S2~f0g00b@S30Q2|!#5B,M!t#&Q!s?227!s?12yg00b`S31Q2|!x$$3O3S3!x'%c@S3!s5$4!u4,2f1O2S35Q1ufMf1O2O3!#F3$i201rpB1120O2O2i211RpB0121O2f0Q!~4%2dQ2eQ2fQ!{a7IfH!{a$Q!{\PKfJQ2ifIO1Q2j!s,%k!s,%UfI!{M0Q2l!s?%!{H6Q2m!sB%!{C7I!{C7!twTLfKQ2ifJ!tw%!s,$k!s,%UfJ!tw4J!tw>J!tw;J!tw5Q!}5-Q!}0-!{[+OQ2tfMQ!{o22wQ2xfMfLfK!{+02{Q2|Q!y#+!xv%Q!xv/!xq,!xl/!vGONfMQ2ifL!vG%!s,$k!s,%UfL!vG4M!vG>M!vG;M!vG5g00c`!zbDOfNf5!#:K&deS36!sY/fO!sR'fNO8!sK%f0S37Q1I!sB%fN!vf$g00g:S38fNO1!s5%hQS39!sM'p!sM,iZS3:!tY+fO!uX$g00jaS3;!sz%g00keS3<!us%3;fOg00lmS3=!#E=%2\O3!#HX$n:S3>!u}$A!sw&0O1g00nSS3?Q1@O1S3@O3O1S3AQ!sP'!xN$1Q!s?%!~K'21x!xX$!{r$!s$,!tP$!v21P!v2+O!v2$Q!v,%!s=$fO!ym%38fO!v$$Q!u{%P!sV&!sC%!uv-P!u[+!sf$Q!ul-PQ!ug3Q!u;/R!u;4!u65!|;DTQ2tfR!|;9RfQ!tm%!|;AV!|;D!v^2R!v^+Q!v^/S!v^$R!v^+R!v^/!sV%R!v^5S!vM+S!v^3S!v^AU!v^H!tl'T!tl$S!tl+S!tl/T!tl$S!tl5T!t[+T!tl3T!tlAV!tlD!xJDXQ2tfV!xJ9VfU!tk%!xJAZ!xJE!v<$V!v<$U!v<+V!v</W!v<$V!v<5W!v'+W!v<3W!v<AY!v<F!tW$W!tW/X!tW$W!tW5X!tF+X!tW3X!tWAZ!tWB!wkD\Q2tfZ!wk9ZfY!ti%!wkA^!wkE8fY!v#/[!v#$Z!v#5[!un+[!v#3[!v#A]!v#D!tK'\!tK$[!tK5\!t:+\!tK3\!tKA^!tK@!wJD`Q2tf^!wJ9^f]!tg%!wJAb!wJE!us$^!us$]!us5_!ub+_!us3_!usAa!usB!t61`!s}+`!t63`!t6Ab!t6>!w%DdQ2tfb!w%9bfa!te%!w%Af!w%E!u^-b!uM+c!u^3c!u^Ae!u^@!sh$d!sy3d!syAf!sy<!vWDhQ2tff!vW9ffefd!vWEj!vWE;ff!uI3g!uIAi!uI>!sf$h!sfAj!sf:!v/DlQ2tfj!v/9jfifh!v/En!v/Gj!u6Am!u6:fN!#J:PmflQ2ifkO1Q2j!s,%k!s,%Ufk!#J:%g00o5S3BQ1Ifmg0108S3C!tj&1LQ13O1Q1VQ1WO1g011@S3DQ1CQ2iflO1O2g012RS3E!s:/O7!wm$!sy+3dS3F!sy'cQ1XQ!sj&j!sV%Q!se&j!se94jS3G!se7k!se1k!se-g0160S3H!sj$!#U~'!vE&1SQ2U!sS$6!sQ%7;S3I!sQ$!sH$!sD'4!sD%8DS3J!sA23!sA%9`S3K!wWNnfm!sh'<g01;5S3L!sL$!vZ&!uz&!uB&!sQ'5O!#?b/!{&BqQ2tfo!{&9ofnfm!{&Es!{&E!wd$oQ!yA;!wi'ifn!wi/!s5&!xP/pQ!y2;o!y21o!s`6!y,:!s`0k!s`0!y$$p!y$9o!y$&Q!x{%p!x`+o!x{&Q3J!s<2!#5#$!xqOqf!sc+<Q!xl-o!xl%!s,$!u%$!sL'!xl2!ut'q!vV<p!vV1p!vV3q!vV<!s`0k!s`0!vV$q!vV9p!vV1q!v@+p!vV-!s<1!vVUrfq!sc'!vV0p!vV%!s,$!u%$!sL'5!|BNuQ2tfs!|B9sfrfq!|BEw!|BJs!w~<r!w~1r!w~3t!w~<s!w~1s!w~3t!w~9s!w~1t!wh+s!w~-!s<1!w~Uuft!sc'!w~0s!w~%!s,$!u%$!sL'5!{T7u!ur<t!ur1t!ur3u!ur9t!ur1u!u\+t!ur-!s<1!urUvfu!sc'!ur0t!ur%!s,$!u%$!sL'5!zpLyQ2tfw!zp9wfvfu!zpE{!zpJw!wB<v!wB1v!wB3x!wB9w!wB1x!w++w!wB-!s<1!wBUyfx!sc'!wB0w!wB%!s,$k!s,%!sL%5!z40!u6$y!u69x!u61y!tx+x!u6-!s<1!u6Uzfy!sc'!u60x!u6%!s,$k!s,%!sL%5!yPJ}Q2tf{!yP9{fzfy!yPDp+01@!ySE!va${!va9z!va1|!vK+{!va-!s<1!vaU}f|!sc'!va0{!va%!s,$k!s,%!sL%5!xo-!tf$}!tP+|!tf-!s<1!tfU~f}!sc'!tf0|!tf%!s,$k!s,%!sL%5!xGGp+01BQ2t!wd$!xM8!w~%~f}!xPHD!xPEIQ1I!s{$!v/+~!vE,p+01A!s?'!sL$!vKW!uL$!sq$!sl-!vT/!s:&Q2j!s0+k!s0+!sX+5!xF+!tf$B!tf/A!tf[C!sq$!sl-!tf3A!tf+A!tf+A!tf+A!tf%!xFGF!xF&D!xF<D!t_,!xLHH!xLE!vH$D!vH/C!vH[Fp+01E!sl&D!vH6D!vH+D!vH+D!vH+D!vH'!tHUG!v]&!sn$E!tH6E!tH+E!tH+E!tH+EO1O5!whGJ!wh&H!wh<H!t],!whHL!whE!v&RI!to&!uP$G!v&$2Lg01<GS3M!sG$O1Q2L!s{&!s6+Q3:g01=^S3N!t2A!t$&HO1O8!v2$!sj%!#[;%!s3$Q!$F/%p,1KO2S3O!s/$!#XO2p+01K!#bX@!x31I!x3+I!x3+I!x3+I!x3KN!x3&L!x3<L!ti$!uS$!x3HP!x3A!s>%f0Q!wF%K!wF2L!wF'Q!wAJK!wA'!se&!wA-LQ!w3>N!#feB!tb,M!tbSL!tb'N!se%!tb-M!tb?O!#dY>!xm1M!xm+M!xm+M!xm+M!xmKR!xm&P!xm<P!tg$!uC$!xmHT!xmI!v|,O!v|SO!v|'Q!tn$!v|/P!v|?R!#hWB!tPLP!tP'R!tU$!tP/Q!tP?S!#fc<!xL1Q!xL+Q!xL+Q!xL+Q!xLKV!xL&T!xL<T!te$!uA$!xLHX!~;K!vjLR!vj'!tY%!vj/T!vj?V!#jOAp+01U!sg?W!#jP:!wQ1U!wQ+U!wQ+U!wQ+U!wQKZ!wQ&X!wQ<X!tc$!uQ$!wQH\!wQK!v%$W!v%?Z!v%IX!v%+X!v%+X!v%+XO1O5g01?0!#=9B!$[7'ra!#=F/,2HHO<!uj$LQ2Pp,!#<$%O2S3P!s7$2sp!$J6,jO1S3QO2S3RO2O2S3S!sb+Q2!z<$O2S3T!$Ko$p,!$Qf%!$BW7!$H9$7O1S3UO1S3V!$Bb33WO2S3XQ3RO2S3YO2S3Z!t='MQ2N!#g>'O!$M0&!#gO'2YQ1c!$9:,2S3[O2Q!u+'\!u+/!#^i'!sm,!#^z&!s[0]!s[1G!s[3G!tJ1m!tJ-^!sm-_!sm1!#qX%O2S3`!sp'!#ql,2S3a!uw&bO2S3c!sd0!$E1'2S3d!sd&!$W0/!w@/gO1S3e!vz'fO1S3gO2S3h!t-&iO2S3j!t-/g01@KS3k!y`$!t4%l!tr'!s;'Q1Jg01AQS3mg01B1S3nQ1Cg01BQS3oQ2U!u}'!se$pO1S3qQ2T!s?/S3rO2S3sO2S3t!t[&uO2S3v!tX/ClS3w!tX+Q2M!tU$!s8'!#[u$g01E1S3x!t+1yO2S3zO2S3{!wL+|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44!#5-%SQ44!#3vF_!#3v%]!#3v;]p+01\p+01[!#3vGa!#HkD!tk%LQ3ZQ43!ttGc!tt&a!tt<ap+01`!uH$!ttHe!ttE!tk%LQ3\Q4!#QAGg!tt&e!tt<ep+01d!uH$!ttHi!ttE!tk%LQ3]Q41!ttGk!tt&i!tt<ip+01h!uH$!ttHm!ttE!tk%LQ3_Q40!ttGo!tt&m!tt<mp+01l!uH$!ttG21!ttE!tk%LQ3cQ3~!ttF23!tt%21!tt;21p+020!uH$!ttH5!ttE!tk%LQ3jQ3}!ttG7!tt&5!tt<5p+024!uH$!ttH9!ttE!tk%LQ3vQ3|!ttG;!tt&9!tt<9p+028!uH$!ttH=!ttEvQ3|g01FJ!#?re!#:{$E!#<J%Ep,1KO2O2g01G^!t,j!sO'O2S45Q2P!s6'Q1L!$kY$46O2S47!tD$I6!tD^A!tD'g01JLQ3O!uM$!#B821Q3UO1S48O1S49O2S4:O2S4;!tN$K_!tNcM!ve+g01M5!uEdg01NQS4<!#Fb&2S4=Q2LQ4<p,1Sg01ObS4>O2S4?!s=%!#Bz+3[O2S4@!s='!#BJ-S4A!s='!#B+&3^O2S4B!s='!#AQ/4C!s=&!#A&&g01PfS4DO2S4E!sV$!#@5'3sO2S4FO2S4GO2S4HO2S4IO2S4JO2S4!u8$L!#>0$4=Q4L!|vGD!|v&B!|v<Bp+02Ap+02@!|vHF!|vD!tk&LQ4?Q4K!ttGH!tt&F!tt<Fp+02E!uH$!ttHJ!ttE!tk%LQ4@Q4J!ttGL!tt&J!tt<Jp+02I!uH$!ttHN!ttE!tk%LQ4AQ4I!ttGP!tt&N!tt<Np+02M!uH$!ttHR!ttE!tk%LQ4BQ4H!ttGT!tt&R!tt<Rp+02Q!uH$!ttH!$X0D!tk&LQ4CQ4G!ttGX!tt&V!tt<Vp+02U!uH$!ttH!$TZD!tk&LQ4EQ4F!ttG\!tt&Z!tt<Zp+02Y!uH$!ttH!$QcD!tk%1wg01QnS4Mp-0p-0Q1CQ31g01RJS4NO1g01S6S4OQ!s3'VS4PQ1Cf1O2S4Qg01T4S4RQ1C!sE$TRS4Sg01U6S4T!s;'UaS4Ug01V@S4VQ4Vg01V`S4Wg01W@S4XQ!sQ&Q4UQ!sG$Q!sB%dS4Y!sB:XHS4Z!sB7f3O6S4[g01XlS4\!se:YPS4]!#O1$Z;S4^!s1&^S4_Q1CQ13O2S4`g01[AS4a!v2$WO2S4bO3S4cg01[dS4dQ!sA%1lO2S4eO4g01\KS4fO7O7Q!u19Q!u+:4O6S4gQ!u#9Q!tz$Q4cQ4dg01\kS4h!s7$!tM%cO2S4iQ10Q48O1O3S4jO4Q4fO7S4k!tZ$3?Q4VO1Q4kO8g01]N!t4,!uM$lg01^0f0f2g01^bS4mQ2}g01_<S4nO2S4oQ1t!s9&\f0f2O2Q4nO3dg01`HQ1CQ2Nf1O3O4S4pi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zX$6i274__p!s4%7i284__p!zt%8!z_+g01`gS4qQ2Lf1!#V%$f0!wh&r!wU$O2Q2Lf2Q2PQ4rQ!#@s$s!s=%!sT$1!sT&t!sB$!|3-6!s+$7!s+$8f0!sU$!%6R~11!sk:;!#]=14u!s71!s$US4v!#^y$Q3!$e;$GO4i297__arith!wT$9i2:;liafast_de!wx%:Q2PQ3X!vI$Q1wQ!#310!~w$Q!#3#%Q4QQ!~k&Q4S!{29!~M8!|=<[!{zB^!s+$`!{r&3gO2S4wO3S4xQ4dQ4e!{p&!}G>!}+C!so%!|a,y!|a1yO8Q4lQ4!vJ%3!{J%!{A%!{9%!{1%!{%2Q!z|4!u0$z!z|4z!z|&{!z|1!sT$|!z|F4v!#`N,Q3d!s4+f4O!tu%9!xS-h!xS8!xV5g01aAS4}!u@$PQ1Cf2O2S4~f!s@$_S50!vm$O4S51!y#rg!y#Ig01b=S52!s4$!#7{$!%Ay%2S53!yE&2[O2S54O3O3S55!yGK!#7h85O6S56!tkA!t2&!yb+57!yb057!ybCi2;4__x!#5g$;!yp9!ys+!yE'0Q2Yf1!uc$O2S58!yz-3Q2PQ58!xd$!yw02Yf2!sX&!y{9;!z%8!#h7+Q3`!${o+!s>+f9O5!z34a!t0%+02[Q!%JHBp+02_!${h%1b`S59p+02`O!${S$1d7S5:Q1I!s;$p,1SQ4>!#A^$!s=,!#P2/!sB4F!sB>!#P<,!sB4!#PA,!sB3!#jJ'4D!sB%!wk%2P!#PG+f!zU$;!wE&!%/Q$5<Q3tO2S5=!#nG$!|q$5>g01eDS5?!t,&ef4f3O4!wf%S5@!wo+000i2<4len'!wk$<i2=2P!s2%=!vL%fPS5A!tu,!#qK$Q1EO2S5B!s6$!w:$O2S5C!u0$g01g`S5D!w:,!uB-w!uB0E!yp$<Q3{O2S5FQ!th1!t`%!tZ/i<S5G!wf53!vj$G!w'5!s?1!#T/-3!#qn&zO2S5H!sK&a!#l4-z!#G?&O2!s$;!#I+Fd!#I+%b!#I+;b!tI$!vM%!#I+F!$kBD!{W%b!wC%!y{+c!{R9c!{R>c!{R>c!{R>c!{R>c!{R;5;Q5=Q5>Q!zv+h!zv1I!y4>Q!zc+cQ5BQ!zJ&Q!zE%c!zE/5EQ5FQ!ssBG!v853!s?0!y|9c!y|3!yq+d!yqT!vQ-d!x$9d!x$>d!x$>d!x$>d!x$>d!x$Mi!x$1J!x$Hd!x$5d!x$6J!x$Ed!x$;d!x$;d!x$<e!x$P!~qGh!~q&f!~q<f!tG$!uw%!~qG!$s\D!x3+f!yb9g!yb>g!yb>g!yb>g!yb>g!ybMl!yb1K!ybHg!yb5g!yb6K!ybEg!yb;g!yb;g!yb<h!ybR!vO-h!wg>h!wg>h!wg>h!wg>h!wgMm!wg1L!wgHh!wg5h!wg6L!wgEh!wg;h!wg;h!wg<i!wgN!~IGl!~I&j!~I<j!tE$!uu%!~IGn!~IMj!yI>k!yI>k!yI>k!yI>k!yIL30!yI1M!yIHk!yI5k!yI6M!yIEk!yI;k!yI;k!yI<l!yIP!vM-l!wI>l!wI>l!wI>l!wIM1!wI1N!wIHl!wI5l!wI6N!wIEl!wI;l!wI;l!wI<m!wIL!}jF30!}j&n!}j<n!tC$!us%!}jF32!}jMn!y'>o!y'>o!y'>o!y'M4!y'1O!y'Ho!y'5o!y'6O!y'Eo!y';o!y';o!y';30!y'N!vK,30!w'=30!w'=30!w'M5!w'1P!w'G30!w'430!w'6P!w'D30!w':!uU2!s?1!w':1!w'J!}-G4!}-%32!}-;32!tA$!uq%!}-G6!}-L32!xe>3!xe>3!xeM8!xe1Q!xeH3!xe53!xe6Q!xeE3!xe;3!xe;3!xe<4!xeL!vI-4!ve>4!veM9!ve1R!veH4!ve54!ve6R!veE4!ve;4!ve;4!ve<5!veH!|JG8!|J&6!|J<6!t?$!uo%!|JG:!|JM6!xG>7!xGM<!xG1S!xGH7!xG57!xG6S!xGE7!xG;7!xG;7!xG<8!xGJ!vG-8!vGM=!vG1T!vGH8!vG58!vG6T!vGE8!vG;8!vG;8!vG<9!vGF!{fG<!{f&:!{f<:!t=$!um%!{fG>!{fM:!x%M@!x%1U!x%H;!x%5;!x%6U!x%E;!x%;;!x%;;!x%<<!x%Fg01jPS5V!$C']HQ1W!%Fd'1wQ4Mg01kgS5Wg01lRS5X!sG-O!&+-$N!%GE&O2S5Yg01ljS5Zg01mOS5[!vQ$XQ3mQ2Mg01mnS5\Q1WQ2NQ4mQ1CQ2NO2S5]!tD,!%H:%!sD%!t%-^O<!$$k3!#zt%!#zo+!#z#?a!t>,_g01nPS5!$$5&!t6-a!#xZ%!#xF:Q5Yf0!#v1$O4i2>7!$&|%!s9$>!vT%Q5WQ5X!uJ,VQ1^O1S5b!vR%!uZ'2?O2S5cQ5ZQ!vH1Q5\!v/45^Q5bQ2?!vV'!sb$d!v3c5aQ!u{+!sy%e!uvDc!uv,!uk%O@g01o7S5fg020>S5gg020ZS5h!|C%O2S5iQ1Wg021:!$gS$1S!z:'!zZ-O6S5jg022MS5k!|~&2NQ2NO4S5lO4S5mQ5gQ5i!v;+5jQ!s?%nO2Q!{af[!x-1WQ1[!{M+46O2S5o!wt:!{9$5]Q1[Q46!wj&!sX%p!wjd_!wj,!sy%q!wjDo!wj3!uO1[Q!zJ'46!xf&r!uO:!uF$5p!z;&!z0fqQ5`Q!y}Fr!u93S5sO@Q5fQ!xu,[!xp,t!xpi\!xp4\!#5?/nO1S5uO2S5v!xxC\Q5u!xx&!sX%w!xxo!sy%x!veDv!xxA\!xx+5u!xx&y!uO:!uF$5w!xxmx!xxJy!xx5z!xx3\!xx,{!xxf!#6{&[!#7w8[!#7o0!}L%|!#7oK!|c'!#7dh!~mF|!xs4!|Z+nQ!|Ih!u['\!vO9\!vO1!z{%}!vOM!z:&!vOj!|DE}!vO5z!vO,!yxg[!vJ4[!vE+46!v@&~!#7;A!v6lq!v6J~!v6=t!v6$p+03?!&I,Op+03Cp+03Bp+03!$c}&!&={C!s],!&>%Tp+03D!sg$!%%g$3BO!%%g%!s0%k!s0+U!s0&!&8y0!sE+!&8|8!sE+!&9#5!sB+!&>D4!#N8DG!#N8%E!#N8;!uQ-!#N8GI!#N8C!wPI!tF%!wPYGp+03F!wP&!%F1'3!%F1'3!%F1'3E!wP7E!wPAE!wP>EO!&Bnep+03H!u?$!u:&F!u:+F!u:+F!u:+F!u:7F!u:AF!u:>!&MG5!ybGK!yb&I!yb<I!uO,!ybHM!ybE!vtRJ!to&!vt$H!vt+H!vt+H!vt+H!vt'3B!#Tx%!%1N,1!%qw9!t,$O!%qz-!s8+!%hk,!ss&!%iP8!si4j!si>!%bI8!si4k!si3H!si+!#XK&!vR&1S!uu&I!%\b/!sR$!sI$!sE-!x&$!vq%!sB4!z/$!%N1Q3K!ta%!sl,!%Q513!%L$'3!%L$'3!%L$'!sX$!%r^3!{z/J!{zAJ!{z>J!{zYO!{z&M!{z<Mp+03L!ut$!{zH!&L?A!s>%f0!y<,L!ztIK!zt4K!z16M!zt?L!zt4L!si9!zt=L!zt4L!zt6M!zt<L!zt4M!zX/L!zt1!sB4!ztXN!ta%!sl,!zt3L!zt+L!zt+L!zt+LO!%zT:!t'$!w7?M!w74M!w76N!w7?M!w74M!w76N!w7<M!w74N!vs/M!w71!sB4!w7XO!ta%!sl,!w73!%R@'3!%R@'3!%R@'!sX$5!#3'<N!#3'@N!#3'=N!#3'XS!#3'%Q!#3';Qp+03P!ur$!#3'GU!#3'RP!y}?O!y}4O!y}6Q!y}?P!y}4P!y}6Q!y}<P!y}4Q!ya/P!y}1!sB4!y}XR!ta%!sl,!y}3P!y}+P!y}+P!y}+PO!%}48!t%$!vJ?Q!vJ4Q!vJ6R!vJ<Q!vJ4R!v-/Q!vJ1!sB4!vJXS!ta%!sl,!vJ3!%W='3!%W='3!%W='!sX$5!}G;R!}GAR!}G>R!}GYW!}G&U!}G<!u+$T!up$!}GHY!}GST!y8?S!y84S!y86U!y8<T!y84U!xt/T!y81!sB4!y8XV!vo&!sl+!y83T!y8+T!y8+T!y8+TO!&#Z6!t#$!u]<U!u]4V!uA/U!u]1!sB4!u]XW!ta%!sl,!u]3!%[['3!%[['3!%[['!sX$5!{m9V!{mAV!{m>V!{mY[!{m&Y!{m<Yp+03X!un$!{mH]!{mK!xK'X!xK<W!xK4Y!x//X!xK1!sB4!xKXZ!v+&!sl+!xK3!%]}'3!%]}'3!%]}'!sX$!&%k2!s}%!tk-Y!u/1!sB4!u/X[!sq$!sl-!u/3Y!u/+Y!u/+Y!u/+YO!%~R,!zR/Z!zRAZ!zR>Z!zRY!%WC%3!%WC;3]p+03\!ul$!zRHa!zRK!wu'\!wY/[!wu1]!sB/\!wu[^!uX&!sl+!wu3\!wu+\!wu+\!wu+\O!&'I23^!tf/]!tf[_!sq$!sl-!tf3]!tf+]!tf+]!tf+]O!&$#'!y[/^!y[A^!y[>^!y[Y!%\&%3!%\&;3ap+03`!uj$!y[He!y[K!wT$`!wT/_!wT[b!u9&!sl$`!wT6`!wT+`!wT+`!wT+`O!&+UZ3c!tM$!sn&a!tH6a!tH+a!tH+a!tH+a!%o`$!xt1b!xtAb!xt>b!xtY!%`&%3!%`&;3ep+03d!uh$!xtHi!xtK!w6R!tV%!v\&c!w66d!w6+d!w6+d!w6+d!w61!#[<-e!#Dx$[!w7/!#Oa-!sF%!w^8!#Eg-!sM&m!sM2g022mS60Q!%i@$!sO&1Q3y!so/1JQ3mQ3n!s{$o!sO/O2O1S61!%k,%!s<'S62O2!$}]%!%YZ&!s9$2PQ3qQ61O!#YC1!y}/f!y}Af!y}>f!y}Y!%e3%3!%e3;3!wP$hp+03!%e3G3m!y}J!x]5g!x]Bh!x]Ih!x]9Q!xX/h!xXKh!xX,3!xX,!s<$S64!xX54!xX,3!xX9!uH/i!uHIi!uHFi!uHKi!uH,5!uH,!s<$S66!uH56!uH,!#]-=j!zxAj!zx>j!zxY!%k7%3!%k7;3!tH$!tl$!%k7G41!zxW!x6$k!x6Il!x6Fl!x6Kl!x6,7!x6,!s<$S68!x658!x6,7!zV>!tw$m!twFm!twKm!tw,9!tw,!s<$S6:!tw5:!tw,9!z,;n!z,An!z,>n!z,X4!%pH%4!%pH;41p+040p+03!%pHG45!z,W!we$o!weE40!weJ!sO%!we%;!we+!s<%S6<!we5<!we,;!we2!tN/1!tNK1!tN,=!tN,!%Np$6>!tN5>!tN,=!y3842!y3@!sE%!y39!sB%!y3U!%t_%4!%t_;45p+044p+04!%t_G49!y3M!w</3!w<K4!w<,?!w<,!s<$S6@!w<5@!w<,?!w<3!t/85!t/,A!t/,!s<$S6B!t/5B!t/,A!xC76!xCA6!xC>6!xCY!%x-%4!%x-;49p+048p+04!%x-G4=!~PP!vu87!vu'!vr,!s9&!vo2!sE+8!sE&!v{%!sx5!sF&!s&$2!sf69!sfB9!sf,!wz3:!wzA:!wz>:!wzY?!wz&=!wz<=p+04<p+04;!wzHA!wzJ!vT2;!vTB<!vT==!vTA=!vT>=!vT5!vk$Q!'s]9!vQ$O5!u#$!t6$!#c`%4@Q!'nI/qO1S6CO1O2S6DQ1^!sD$_!&:f38O1S6EO2S6F!'fD$6G!%gC$6H!#OI%!t-:2Q2B!~x%I!t3%JQ1^Q6F!s\:3gO2S6K!tW/p!&@T%2q!sg%L!tO&M!tO&N!tOC12Q1!#IM%O!wb%S6PQ1^p,1S!sbDSO!#:d%S6Q!sZ$!&%+%!s^=O!sT%R!u:,25!u%&S!u%&T!u%F2!'zc$6U!tM'V!v34!wW%W!t'&X!t'&Y!t'C!&Cp'2S6Z!wT$W!sY@!y5$!sT$[Q1^Q2E!u4G!'ga+2S6\!s^$@!t4AI!uf%]O2S6^!ub'!zB'2:O2S6_!tHG2!tH'S6`O2S6a!vV,6_!vJ&b!vJ&c!'wH&!st53f!sj%dO2S6e!sj$!t[&!$/\0!s$/!tk0AQ!|_%!|04AQ!{k:AQ!{`%!{94AQ!zo;AQ!zU?AQ!zE%!z/4AQ!ye%!yC4AQ!y%:AQ!xl:AQ!xM:AQ!x5%!w|4AQ!wZ%!wD1AQ!w+I!#8zFE!#8z%C!#8z;Cp+04B!tF$!#8zGG!$CXC!u?+C!xf;D!xf;D!xf;D!xf<D!xf@D!xf;D!xf;D!xf;D!xf;D!xf;D!xf;D!xf8D!xfL!sq-E!vi;E!vi;E!vi<E!vi@E!vi;E!vi;E!vi;E!vi;E!vi;E!vi;E!vi8E!viH!|OGI!|O&G!|O<Gp+04F!tD$!|OHK!|OMG!xK;H!xK;H!xK<H!xK@H!xK;H!xK;H!xK;H!xK;H!xK;H!xK;H!xK8H!xKJ!so-I!vN;I!vN<I!vN@I!vN;I!vN;I!vN;I!vN;I!vN;I!vN;I!vN8I!vNF!{qGM!{q&K!{q<Kp+04J!tB$!{qHO!{qMK!x0;L!x0<L!x0@L!x0;L!x0;L!x0;L!x0;L!x0;L!x0;L!x08L!x0H!sm-M!v3<M!v3@M!v3;M!v3;M!v3;M!v3;M!v3;M!v3;M!v38M!v3D!{;GQ!{;&O!{;<Op+04N!t@$!{;HS!{;MO!wm<P!wm@P!wm;P!wm;P!wm;P!wm;P!wm;P!wm;P!wm8P!wmF!sk-Q!uo@Q!uo;Q!uo;Q!uo;Q!uo;Q!uo;Q!uo;Q!uo8Q!uoB!z\GU!z\&S!z\<Sp+04R!t>$!z\HW!z\MS!wQ@T!wQ;T!wQ;T!wQ;T!wQ;T!wQ;T!wQ;T!wQ8T!wQD!si-U!uO;U!uO;U!uO;U!uO;U!uO;U!uO;U!uO8U!uO@!yxGY!yx&W!yx<Wp+04V!t<$!yxH[!yxMW!w1;X!w1;X!w1;X!w1;X!w1;X!w1;X!w18X!w1B!sg-Y!u4;Y!u4;Y!u4;Y!u4;Y!u4;Y!u48Y!u4>!y=G]!y=&[!y=<[p+04Z!t:$!y=H_!y=M[!vn;\!vn;\!vn;\!vn;\!vn;\!vn8\!vn@!se-]!tq;]!tq;]!tq;]!tq;]!tq8]!tq<!x_Ga!x_&_!x_<_p+04^!t8$!x_Hc!x_M_!vS;`!vS;`!vS;`!vS;`!vS8`!vS>!sc-a!tV;a!tV;a!tV;a!tV8a!tV:!x%Ge!x%&c!x%<cp+04b!t6$!x%Hg!x%Mc!v8;d!v8;d!v8;d!v88d!v8<!sa-e!t;;e!t;;e!t;8e!t;8!wKGi!wK&g!wK<gp+04f!t4$!wKHk!wKMg!uu;h!uu;h!uu8h!uu:!s_-i!sx;i!sx8i!sx6!vmGm!vm&k!vm<kp+04j!t2$!vmHo!vmMk!uZ;l!uZ8l!uZ8!s]-m!s]8m!s]4!v7F51!v7&o!v7<op+04n!t0$!v7G53!v7Mo!u?750!u?4g024;p,2dsp,3HWFO!$&b&!%$]&!#}f+2S6fQ2M!s8,!&z7,9O1S6gO2S6hO!#~4%o!%>UR53p+052!vY$!%>UM!s]&!%:'W54!sg$!$I7$52O!$OO%!s0%k!s0+U!s0&!%7o35!$7R@5!$7R=5!$7R5!}#H5!$7T%5!$7T;55!uQ,!ynH!',5D!wPI!tF%!wPY7p+056!wP&5!wP+5!wP+5!wP+5!wP75!wPA5!wP>5!wP9!u:U8!u?$!u:&6!u:+6!u:+6!u:+6!u:7!$8s@5!$8s=5!$8sX5!$8s%5!$8s;59!uO,!ybH!'1{D!vtS:!to&!vt$8!vt+8!vt+8!vt+8!vt79!vtA9!vt>9!vt5f1!u7T<!w0&!u7$:!u7+:!u7+:!u7+:!%@f25<!%8pG5;O1O!%8p/!s8%!%+u05<!%,`=!si1j!si>!$|&;!si1k!si3!#9|&!'0Y+!vR&!$s~&!sT$!$s~/5<!$fL,!sE$!z;$3J!sB8!xJ$!$a6Q5=!ta%!sl,!$a615;!wx+;!wx+;!wx+;!#ZyU5@!},&>!},<>!ti,!},HB!},D!x0+>!yhI=!yh4=!x}6?!yh?>!yh4>!si9!yh=>!yh4>!yh6?!yh<>!yh4?!yL/>!yh1!sB4!yhX@!ta%!sl,!yh3>!yh+>!yh+>!yh+>!#]X6!vL+@!w7??!w74?!w76@!w7??!w74?!w76@!w7<?!w74@!vs/?!w71!sB4!w7XA!ta%!sl,!w73?!w7+?!w7+?!w7+?!#_[S5!'='%5!'=';5B!tg,!}wHF!}wMB!xq?A!xq4A!xq6C!xq?B!xq4B!xq6C!xq<B!xq4C!xU/B!xq1!sB4!xqXD!ta%!sl,!xq3!%a&'5!%a&'5!%a&'!sX$5!}$:D!vJ?C!vJ4C!vJ6D!vJ<C!vJ4!+$5-!sE$!vJ-!sB4!vJX!vO%!sl-!vJ3C!vJ+C!vJ+C!vJ+C!#c7Q5!'DJ%5!'DJ;5F!te,!|;HJ!|;MF!x+?E!x+4E!x+6G!x+<F!x+4G!wh/F!x+1!sB4!x+XH!ta%!sl,!x+3!%bn'5!%bn'5!%bn'!sX$!#dh/!u]+H!u]<G!u]4H!uA/G!u]1!sB4!u]X!ta&!sl,!u]3G!u]+G!u]+G!u]+G!#eoO5!'J7%5!'J7;5J!tc,!zaH!'J7D!w?+!%`v;5!%`v35K!v{/J!w?1!sB4!w?XL!sq$!sl-!w?3J!w?+J!w?+J!w?+J!#fv0!u/+L!tk/K!u/1!sB4!u/XM!sq$!sl-!u/3K!u/+K!u/+K!u/+K!#gjM5!'Na%5!'Na;5N!ta,!yFH!'NaD!vi+!%ZG-5!%Zc05O!sB/N!vi[P!sq$!sl-!vi3N!vi+N!vi+N!vi+N!#h^-!tf%P!tf/O!tf[Q!sq$!sl-!tf3O!tf+O!tf+O!tf+O!#iLK5!'R<%5!'R<;5R!t_,!xOH!,'FE!vH$!%UJ-5!%UJZ5Tp+05!#3M&R!vH6R!vH+R!vH+R!vH+R!#j:+!tHSU!v]&!s-$S!tH6S!tH+S!tH+S!tH+S!#j}J!'U0%5!'U0;5V!t],!whH!,&dE!v&RW!to&!tS$!%Q#$2L!+;$$5WO1!+9D-!s6&!+00L5V!+00%5X!se%!y>%;!s3$!++D=5Y!+?5M!td%j!s0+k!s0+U!s0&!wsI!'X/%5!'X/;5Z!ti$!uE$!wsH!'X/A!s>%f!+?5%5Y!w32Z!w3SY!w3'[!se%!w3-Z!w3?\!+?5K5[!tbSZ!tb'\!se%!tb-[!tb?]!+?5K!tb%j!s0+k!s0+U!s0&!xmI`!xm&^!xm<^!tg$!uC$!xmHb!xmI!v|,]!v|S]!v|'_!tn$!v|/^!v|?`!+?5j5^!tP'`!tU$!tP/_!tP?a!+?5I5_!xL+_!xL+_!xL+_!xLK!'A>%5!'A>;5b!te$!uA$!xLHf!~;K!vjL`!vj'!tY%!vj/b!vj?d!+?5D5c!sg?e!+<2G5c!wQ+c!wQ+c!wQ+c!wQK!'9v%5!'9v;5f!tc$!uQ$!wQHj!wQK!v%$e!v%?h!v%If!v%+f!v%+f!v%+fO!$$D$5!'~A_!&B+3\Q1!,bA%5u!$yj%i!&LGA1^Q6E!&Np%!sX%jO!&LRg!&Np$!sy%k!&BBB6i!&YV3>Q3;!v5%g026aS6lQ!&bl%!&Lk%g027>p!&YP>!&M2$6mO3g028JS6n!si&6mO3!xK%2!$+U$!#Qp%g028gS6oQ1<f0O2S6p!vl%6pQ3hO2O2S6qf4f1f2f1f!yX$i2?2Hx!y^$?!s+$2Q1=Q6q!yI0k!yI1!sQ$1122g029Q!z]$!xh++05!#Un%!$-o,jQ2@Q1^Q2!sS$i!yR&:g!t&$!sa/!z-$H!sa/kQ2;Q1^Q!+@z/X!sR$O1O2!so$<!ts$l!so/!zm$I!so/l!%$Y'gO2S6rQ1^!sx+!sl$=[!sP&m!#U_;lO1p+04aO7!s~,mQ6_Q1Z!%1''5!%G9$5g02>h!sJ&n!sx<m!sx%b!sx/nQ25!ui'!&h%+!%1s25!%FP'!u|&@4!sf&o!t<<n!t<%c!t</oQ1a!wb$]!sK,!u6&AAQ1K!w{&o!sa$5nO2S6sQ2NO2g02AcS6t!y=$CQ!s<%3g02BFS6u!s6&2O2Q6u!sm+60!sm%oO2!sD$Q2}Q!sh+!sK+1!sK$60!sK%!+@9F6!$0\%6!$0\7}Q1Bf2g02BcS6vQ!s%1!s\&6g02CeS6w!w@&!wCA6!%@H'O2S6!tP$!$-/$3Q2<Q!sk0!zs0!s^$2S6y!sX/1yQ1aO1S6z!s`,!wT'!t7%S6{!sW26_O1S6|!sW$Z!vX$T!sW1}!tb0A!t$'!w%'4!w%%!sG&S6~!u-,!{{+2S70O3Q6~n010!s#$20101!#:LD6!$48B1!x`32!t]%1!x`&S71g02DbS72g02ECS73g02FKS7!{J&64g02GQS75p+066g02HUS76!wi$0Q1C!{Z$!s0$Q1Q!s9'!#:$$!s='!|1&!sC&+062!s@'!xhA3!%30%77O1S78O2S79!s`-!x]1!&n]$7:!sG&!wk+!-&$$7;!s>']!s>1<!s>'Q!s;&!s6&!t++31Q1CO1O3S7=!,k{$!s$1g02I2S7>!s0$J9S7?g02K<S7@O4S7AO3S7Bg02L@S7Cg02MHS7DQ1V!s%o5bO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_Q24Q1^Q!uW+!s=%`O1S7aO1S7bO4S7cQ30Q73Q7CQ7DQ!so%dQ2:!s`,!sS%eO1S7fO4S7g!sX%g02NPS7hg02OXS7i!se$!tQ$jQ1T!%=p01Q!+SZ&!xU%kO3S7lQ7iQ7dQ6gQ1rO3S7mO2S7n!t^'hQ!sH&!u>%!sH$oO2S7p!u$-!t9%^g02P^S7qg02QfS7rQ7qQ7_g02RnS7sQ1!v`$tO2S7uQ1dO2S7vQ7s!--]$7wO2S7xO4S7y!tJ-iQ7vQ1l!u>$1Q!-2Q%7zO3S7{Q!ty%|!sU-{Q!tk%}!tk-!sf%!$-Y%7sQ2NO1O4S7~!v_+T6S80Q4ng02U>!sI'!sQ-81!ub1r!w\$uO4S82!tK-o!t_%83!sT-_!v8%!xl-eO1S84O1S85O1S86O4S87!t-06`!sX$qQ!v`'!tY$:O1S88O2S89!v[%8:Q!vS$8;O4S8<!vS08:Q1lQ!vF$8=!v2%8>!sH,8=!ty&?!tG,!sY%!vF58@!tk1d!tk$_O4S8A!s@&80Q33g02V0S8B!v^7C!si1]Q1^Q89O4S8D!vJ02:Q1ZQ7DQ!v?%EO4S8F!x|1!v1%dQ!y^$8G!v%&H!ue,I!ue&J!ue-I!ue&K!ue-H!ue:L!uK'!xc/d!x50!x$%MO1S8NO4S8O!u~/Q8BQ8N!}=$`O1S8PO4S8Q!u;:sQ6!%l^$!u=%R!u=,S!u%&T!u=-S!uQ&U!u=-R!u=:V!u=4!tI1!ya%W!tG&X!tG,Y!tG&Z!tG-Y!tG&[!tG-X!tG:\!v^96g!v^-!vY$]O1S8^O4S8_Q31Q73O1O3S8`O3S8aO3S8bO3S8cO3S8dO3S8eO3S8fO3S8gO3S8hO3S8iO3S8jO3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8rO3S8sO3S8tO3S8uO3S8vO3S8wO3S8xO3S8yO3S8!u}${O3S8|O3S8}O3S8~O3S90O3S91O3S92g02VbS93!#>M&!#GY%79Q79f5g02X0S94Q1CQ79Q1C!#Ez&xf0O3i2@1zpB012@S95!#Q7%!#Mn$!#PE3!',}J!+/#&53O3S96g02XNS97Q96!#PHA!tV$!+,t$;S98!tV&!#AU%Jf0f1O2S99Q99O3pB!'~7+S9:f0!#@,5!%^0+9!'3`,O2!#QS$!s+$:S9<g02Y5S9=!v=$!-8^$YQ6EQ3m!'-t$9>O2S9?O2S9@O2S9Ag02YUS9BQ79Q9@Q5W!#Q0%2NQ79O2S9CQ2M!sC%O2S9DO2S9EQ2LQ!s?+!t5/6EO2S9FO2S9GO2S9HO2S9Ig02Z8S9JQ9CQ9D!s+$Hg02Za!s1$CQ4mp-0Q9CO2O3Q5Z!vJ&2MQ1Cf0!#Qs%2!x9&g02[GS9KQ2M!#RI%1i2A1y!sM$A!sS%S9L!yH%!#V=%79O2Q9@Q9Gg02[eS9!y,'!s%0b!t=/!s1:b!sS&!s~$g02\KS9N!tg+\nS9OQ1b!tg&4O2i2B1m!sc$Bi2C1n!s1$CQ1cQ1c!'5l&cO2Q9?Q9FQ!tf82Y!tfE!sJ$!tf+Q!ta'Q9OQ2Y!t\,!tW%!tR&!wt$Q6jQ9>Q6Eg02]RS9P!#Z0%!s%%3m!yN$!tA85[!t;&3mf0!zG%!wA%QQ!#ZX$6jO<S9ROBOBO<O6S9Sg02^7S9TQ77O1S9U!y}'8O2S9VQ9TQ3pO1S9W!s?&3qO2S9Xg02^\S9Y!-C^'9Z!%^N&!zQ$[!s4&!sB%\!sB'D!#^|&!s+%S9]Q9Y!%XV'9^!sN'5O2S9_Q!s_+6S!s_3`g02_MS9a!w~$dO2S9bQ!',[%cO2S9c!tP'dO!',t'!t3$d!so1e!sN'!s\$fQ4Mg02`5S9g!t$%f1O3pB0000i2D2Ha!vq$DS9hQ!sS$Q9\!#N8,DS9iQ!tb%3QO2S9jQ!tW+3Q!tW+3R!uE3k!st'!tD$3Q!tD,!t>'l!sH&!ss&!sh/!sF$m!tF&49O2S9n!tF,49!tF+!+4E/!tF$o!tF049!tF5p!tF0!+5/1DS9q!tF&2:O2S9r!tF,2:!tF+2W!tF3s!tF02:!tF5t!tF0!sh0!sF$uQ9YQ!%a'&9v!y?'LO2!yM-M!tF3w!t|&6gO2S9x!t|,6g!t|+6h!s\3y!t|06g!t|5z!t|0!sh0!sF${!vD'_O2S9|!vD-_!vD,`!tF3}!vD1_!tF5~!vD1`!tF2:0!tF'RO2S:1!tF-R!tF,!|k3:2!tF1R!tF4:3!tF1S!tF34!tF&9FO2S:5!tF,9F!tF+9G!tF36!tF09F!tF57!tF0!sh0!sF$8!y+$!%`]%:9!wV'_O2S::!y/-b!tI3;!s_$!%i;%:<!sN'F!ye0!u#4=Q9YQ1a!s\&>!sN&1aO2S:?!s_,1f!s_3@!t=$!%ey%:A!t/'W!t=0X!s\3BQ9Y!-RN':C!wD';O2S:D!s_,2I!s_3E!+@z$!+@}+!s%D30Q4Ng02`YS:Fg02aES:G!#<@$anS:HQ1CQ7KO2S:IQ!s?$Q!s:&JO2S:J!s:01\O2S:K!s4'WO2S:LO3S:MO3S:!#cN$bWS:OO2S:P!tI%Q:F!s~1MO2S:Q!s~1]O2S:RQ!ss%SO3Q!si%T!si'!s/+P!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!#R#$!#gB6!s$~!s$~!s$Y!+]h+!+X3$!s+5PQ1Cf9O2S:Uf=!#~e&O4f=!sG0:O2S:V!sG/O4f2!sI&!s:&f5!sY0<O2S:Wf7!sY/S:XO4f!t\1!sd'4!sd0;O2S:Y!t?23!sY26!sY0=O2S:Zf8!t?1[O4O4!+Z[C!'Q6A4d!+Yt%28O2S:\!+XH&:]!+_$+!t$\53!su+^!su`:\!su2_!tlf!+\d%4O2S:`!t$+a!t$`!#[t$53Q:`O3Q97!s7&:\!t<&3UO2O3S:b!t>+c!t>DX!tU[!uW&RO2S:dQ!+_Q/gO2S:eQ54O3S:fO3S:g!v1-NO2S:h!#]u'!t8E:hQ4wO3S:iQ4dQ:d!sa&O7S:j!uV~!uV%!~A$kQ4bO3S:l!tO$!u2I!t|&k!t|-m!t|w!tc&d!tcIg!tc4n!va|g02cCS:o!vl-hO2S:p!zm'eO2S:qO3S:rQ!s-%s!w#Ur!uB-t!w#xs!w#U!tc/u!tc~k!tcIl!tc4v!#47`!'on$PO2S:wQ5`Q:!'\D&S:x!t$DY!t?U!#6R%!#6G+y!}yH`Q:bO3!sa$!+{y$iQ10Q1jO1O3S:z!st+{O7S:|!u/}!{8+S:}!+mX:?O6S:~O7S;0!tW~!yG'S;1!tW;@O6S;2O7S;3!#:Le!~W&nO2S;4!s4'!/1J%2S;5!we%:f!tf+6!#<ke;4!su+7!vkz5`Q;5!t4+8!vk;AO6S;9!+y$-!x&\!#rq'S;:!sVA96Q5`!{Y-<O3S;;!~\,;<O8!s$E!#t$Fi2E4__x3!s4$Ei2F4__x4!s4$Fi2G4__x!sV%Gi2H4__x!s^%Hi2I4__x!+tl$Ii2J4__x8!s4$Ji2K4__x9!s4$Ki2L5__x1!#^u$Li2M!s5$!,+Q$Mi2N!s5$!#m4$Ni2O!s5$!t^%O!s+$!+ux%i2P4__p!s@%P!#\2S2PQ2Nf;O2S;=!s3&2O2S;>Q2Pf=f3O2!s<&6O2S;?!#w/+5f7O2Q1Jf?f@O2S;@O3Q4qQ!+rI$>Q2Yf:!+z#$;AO2S;Bf?O!+w-&?!&Ia$;Cf>O2O2!s]/3WO2S;Df@!sS+@!sS&E!sS3?!sS&F!sS02Yf<!tF&GO2S;Hf?!s]0Q1Kf?f>O2S;I!s,%JfB!sf+B!t;&KQ;I!s]4@f?O2S;L!s,%M!s]02Yf>!+z%&;NQ;L!sd4A!vE%O!s,%P!tC1!u?$QQ;O!s]$2MQ1Pf!vU$R!#yL'f<O2S;S!sZ&<Q1JfGfH!sV$!,_>$!sP,!uo$TfJ!s:/FO2S;UfL!tD+CfAO2Q2YfD!u-+V!sR&DO2S;!#zn$MQ2NfCO2S;XfP!sv-!u-$!s?%Y!u$%;YQ!/3v$S;Z!#c_-!s+~!s+'!+}S0E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!+~=%!s+$Pf0Q2Pp+06M!$>|%N!%&;$YQ3iQ3rQ3!-La+!$?5'!$Q6-K!%Uo,!$@R$NO!&[,+!st$1S;[!t0%!$$M4N!$$M';\!$$M+fIfJp!,LQ&Cp+02Gp+03>p+03?p+03@p+03Ap!'mf&Cp+04Ap!&=M&Jp!%j#%6:p+06;p+06>OR!$%I$i2Q8__sat22!,$c$Qi2R!s8'6!s8$Ri2S!s8'7!s8$Si2T!s8'8!s8$Ti2U!s8'!$&E$Ui2V!s8&3!$U2$Vi2W!s8'1!s8$Wi2X!s8'!$'%$Xi2Y!s8'!#7U$Yi2Z!s8'!#7a$Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8&4!u&%`i2a!s8'!u&%ai2b!s8'!u&%bi2c!s8'!u&%ci2d!s8'!u&%di2e!s8'!u&%ei2f!s8'!u&%fi2g!s8'!u&%gi2h!s8'!u&%hi2i5cstr!tm%ii2j4cstr!s4$jO4O3O6O8Q2nQ4O!/#x$;]Q;]Q!%OU%?Q;]O1S;^g02cfS;_!$2_%5!/B[$g02dfS;`Q!$J7$7Q!$J2a3!s@&6x!s/'y!s/'}!s/'{Q!$H{-4O1Q!$Hb8Q7>O3Q7?Q7@O4S;aQ7_O2S;bQ24O2O1Q1^O4g02ejS;cQ;]f0O2S;d!%R%&g02fLS;ef0O1Q;`Q;aQ7bO2O3O2i2k2bspB012kO2S;feQ!$M>+Q7AQ7cO4S;geQ72Q73Q7BQ7gQ91Q!$6=-;Q1^Q7:Q7:f8Q!$68%:!v3$!$68$yf0O!#=K$@S;h!$63%98Q9:f0!#3/%5!#3Y,O!$3w0;iQ9=Q7:!$2|$;jQ9B!s4%!,:C-!#>HA!#dJ%!#qz'!#s'1EO2S;k!#r'0YO2S;l!s:1!$;x$O2S;m!#rD$;nO3S;o!wi$:OO2S;p!t:4!#s''K!ss1XO2S;q!sn&rO3S;s!sl+t!sl&!s/,p!s/4!sJ~!sJ&!#uJ2LO2S;u!s:'!#vS07IO2S;v!s:&!vk25bO2S;wQ!vH%S;x!{<&!uc%y!tX<!tO+!t#+!t;&HO2S;zQ!so%!sm&{!u+:GO2S;|!tJ$!sP&}!uq=}!s/4!sJ>{!sna{!t:O!t^k!yU~!yU3!sJP!w|21[O2S;~Q;r!w|'<0!sP&!s/+!sk>!zG,w!s}1^O2S<1!s}$O3S<2!t++3!t+'3!t+<!sJH!tt>}!ua4!#4501ZO2S<4!tk$S<5!ti+6!s^<;zQ<2!{i,<7!t9'!yq4!u26}!sJO!sw'!t1+!td+!sn5!wL,!#32'IQ;s!tv-8!st3!u#~!u#+!tC'!#3v+!w{G!xkP!y7\!#wX~!#wX~!#wX~!#wX%!#uG&2!#v24PQ1Cf6O2S<9O4S<:O4S<;!#va98!sU&5O2S<<!#vO,!#vE-8O2S<=!#vE-S<>!sa+7O2S<?O4S<@O4S<AO4S<B!,R:Z!#d$G!#qH$;4!#q=$<CO3S<DQ!#w8+GO2S<E!#gfG!sz%<E!#q=$<F!#eb/O7S<G!#q=|:p!#q2$<HQ4dQ!u#+S<I!sdA!tt%:p!tt-J!ttw!tf%!v++!sSBD!tc4K!vY~o!s+$q!x`'1O2S<LO3S<MQ!s-%N!vr2O!vrG<M!u5-P!vrxN!vrT!tc0Q!tc}!x&+!y+G!tc0R!#iN_!}q&!,[B'<S!suaF!su2T!suaH!su2U!su`!#sZ$<L!su+V!#l3v!+]z%vO2S<W!wu0S<X!toBq!uf2YO7S<Z!#qn|!}Z-[!#n%::O6S<\O!#oWZ:y!t#;;O6S<]O7S<^!uX}!|g+S<_!tW;<O6S<`!uXF!#5rD53Q!#t&&<C!tH+!$0mC:!ux[!#s$<=O6S<b!uK-!#qTF!#qRF!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!#p0-!#p$$i2l4__p!#qz$l!#XoG!#n%'0Q2Yf3!#mm$<cO2f7!#je'7!#mH$<d!%7d$!sZ,7!#lD$<ef8!sS+8!sS&f!#Am$!s2$h!sY,8!sY&if2!sY+2Q2Yf5!tI&jO2f8!#mp38!st%k!s,%lf:O2S<m!sf&:!tA&nQ<kO2O2S<o!sc09!#Cf$p!s,%qf4!tH+4Q2Yf7!tH&rO2Q<p!tI4:f9O2S<s!s,%tf;!sd+;!uB&uQ<s!tF%v!s@&6Q2Yf9!s~&w!,jg%!sB&>!t|&x!,r=$<yQ2PQ;D!sI&MQ1Pf=O2S<z!#nG%4vQ;I!sd$f?!,kt%!#oY+BO2S<{fC!s:%;SfE!sD/CO2S<|fG!tJ%;@Q2YfA!td&}O!#uL&@O2S<~!#oq+BO2S=0fK!#oq1A!s?%1O2S=!tw$=1!#ot%!#oe~!#oe%!s+%!#okT!#oM/!s+$l!#oS'4!#eT%5O!uJ$3Q3YQ3bQ3i!%:i,!#oJ7!sc&!#cF3p!,Z}&fp+02gp+02hp!,On&jp!+S&&Ip!+Qg&hp!'h4%!'Y8$5p+04Ep!%MF&bp+05eOM!#dC-!#i`+!#iX-;^Q!#iK2!#fm&dO2S=4Q2:!#gU'Q!#gF+Q!#gA0f!#gA$!#g;'=5!#g;3gO4S=6!#g;-nQ90!#eg'!#3m;!#RP$!#Wo+!#dA&;~!#d6$=7!#Uz&=!#T]&!s/~!s/~!s/~!#V'i!#SsG!s+%<?!#Rq/=9f4Q<9O4!$KV,!s_'!#S\&<>f5!$Jk-O4!#S/}!$3W$}O2S=:Q:fO3S=;!#BP/!#GoF=:!#?%&=<O7S==!#O;|53!#Rn$=>!ttT!$Kh'O7S=?!tqw!tc%!v++!sSB;!tc4@!vV}!$Du%`!$DW$=A!s-&B!#H+0=C!x]HA!u&-D!vgxB!vgT!tc0E!tc}!$RF+=F!x|H!tf/!#[oC!$D,D!$=wD!$=J[;8Q<\O7S=H!sg,!z/fwO3S=I!#P~%7kO2O3S=JQ4d!~1-!%ZR$gO2S=KO3S=L!xhH!sf21rO2S=MO3S=N!t,,!tI+1TO2S=OO3S=P!x2+QO7!#K#~!#K#%!#J\F6Q2Yf4!#E1$=R!#J\+<df6O2S=S!#JU-2Q3W!#I\$!sI$ff2!#Ju03!#G~$=T!#Ju/2Yf6!t/&UO2S=Vf3!#Hz33f8O2S=W!s,%Xf!#HD%<nQ=W!sS44f9O2S=Y!s,%Zf!#Hq+:Q2Yf8!t;&!s'$\Q=Y!sg45f:O2S=]!s,%^f6!sg+6!u8&_Q=]!$:M,;O2S=!-vD%!#Jv$Q2Yf;!t7&aO2S=bQ;=!#HY+!sW$cfAO2S=d!#K\0!$N@$=e!zS$S=f!#KW$6gO!#Mn+;!yk$Q1JQ=e!yW$O2S=g!#H~c!#HTUf0Q=3!$8R7!$8I45!#H/%!#HK+!#G}Ch!#GZ2C!#GZ-!vV,;`Q7AQ7jO2S=h!vW&i!s?-dO2S=j!~%&k!vf'Q=j!}T&l!s4$h!}C&mO2S=nO2!#GK3nO4!#GH-pQ8~!#GHT!$$R$FO2S=o!#zr3!#Ge-!s/$<4!s8'l!#y=$=pO3S=q!#C{'!#H&$r!t53<1Q!#HI,s!#EC&!s/+r!s84!s/br!sAX!s/~!s/@!#H@w!#tY,!#Gd7<?!#G_~!t5$E!#GT%t!#>S/!#:NJwO3S=u!#B[/O7S=v!#@Fv!#hl$!tqJ!tc%!#qY-=w!tcZ!#tQB!vY%!t90x!t9Z!#BiCu!#Bi3y!t9[C!uLG!t90z!#Ed|!#qFO!tc0{!#Ea~!#EaL!#EBa!#Dv724O2S=|O!{X+=QO7S=}!#Co~!#CoM7Q=RO2f1!#;c$4|f7!#AM,<e!#fT/3gO2S=~!sI1if9O2S>!-^^$Jf9Q=UO2S>1!#fs/=X!#e{/3gO2!#CH0=Z!#e^/=[O2S>2!#C'0=^!sJ'<u!#Bf&=`Q!#BA$!#B,'!#Ap&24!sG%!#AV~!#AVA!$Ry0!#AQ=!%vj-!#AVk!#A@/_O2S>3!zK%>!wQ+Q>3!#A@$>5Q=mO2O2S>6!#A53pO4S>7!#A8-yQ8}!$Io-1UQ1^Q1mQ1mp+05n!$Ir%1!%Q&$!$^|$m!$Ir,>8!%QF&mO2S>9Q9=Q1m!$IN$>:Q9B!s4%g02gIS>;Q1a!%UC$><!&#8&CQ6E!%rD$>=O1S>!s<'1aQ1J!%Uv%1_!s_,?O2!t3$!s6'@!%sa+S>Ag02gjS>B!sF,C!%GZ&!s4$D!#jW+>@!#It$>@!sB$!ys'S>Eg02hQS>F!sk,GQ2M!tv&2S>H!#I}%6E!sk&PQ>@!%z}%!sk'Ig02i8S>J!sk,KQ>=!uS&>?!ui$!sS'Lg02i^S>M!sS,N!sS-@Q1a!sS,OQ>?!s='C!$MG1Q!#3+:1!#FH=!uJ$P!s:'!$LJ&;~g02jDS>Q!$P}$jmS>RQ!&/%%!#gA$>S!#A|%:OO2S>T!t-:!sC$U!s:%g02kVS>V!s1%l?!s-&`!$n8&>WQ:QO3S>X!$?N+!#H1'>SO3S>Y!tC0Z!tC&!s/,T!s/4!sJ~!sJ~!sJh!wR+!wG'Q!vx+;k!vo&[!vm-\!s^F!$HW'|!wa,!#Kz'!sy%]!#H1,!t#%^!u==!sA+\!sJ=\!sJ~!sJV!v=>!$SK'!vF,z!vF6!s8&!$W4&;q!s/'mQ!|e'!s$1!vf&_!tY'!vok!snG_!snF!x'~!x'X!v>b!#3^~!#3^~!#3^{!$L>~!$L>~!$L>pS>`!%Ds=!#V3&:!s6&:Uf:!%C9/2Q<:!%Cy;3Q<<O4S>a!sf+!#Vy%=!sl/!sC+!s]'7Q:V!#W=$O4S>b!#WBCS!#L}T!%&7$!&F5'S>!%?g,!%2U\!#xr$iO2S>!%7+&S>e!saA>d!tX0O7O8S>f!#RgC!s=8g02m>S>g!u7U6kQ97Q5_!tT'6S>h!tR,!#o'EdQ=OO3S>i!%Cu+!$P#$6kQ4`O3Q>dO3S>!$@X&O8S>k!#UDv!#\c'<CO3S>!%?ZN!u@+4wO3S>m!#\c2>n!#\c|!tqJ!tc%!#[P->o!#\cy!vY&!t9/p!uvxN!uvT!$L]->q!uv[O!uvG!t90r!t9C!$N:a!tA%!$Id+>s!suam!su2!%ELC!$MeD!$M8D!$Kd~!y<+S>uQ!$HoG!t99<_Q<bO7S>!%E4a!#37$!&/;$Q!$IX/>!#g2C!%SiE!%>/[!$&Y+>x!$J,:>O6S>yO7S>!#eL,!#;A\!$5;$`Q4eO3S>{!tN+|!zbB{Q5`Q!%>2->!#b\7!s$/S>~!#bosK!s+$L!#b{%B!$Km+!#W/J!#Y~,f:O2S?0Q2Mf:!#Z#0?1Q>=g02mbS?!s:+3!%<r+:Q1T!#|3$2YQ6Ef2O2S?4f;O2S?5!#X~'?6!#dQ+9Q<jO2S?7!$#e+f9O2S?8O2S?9!sO/3WO2S?:!$J20gO2S?;f9O!t9$<!sV,:!sV&=!tL%>!sY+<rO2S??f:!sY%@!#eB&tf=!t#+=!t#&A!$K3&?B!$#7/;!vA%!%bU$?D!s`0<wO2S?EQ?C!s`%F!s`0<!t]%G!s,%H!tB1!u#$IQ?G!s`%J!s@&?Q=aO2S?K!$LH-A!tq&L!s;/@!sj&M!$L]$?N!$&&%?O2S?O!$LR,!/bU$fA!$LR%S?P!xl,EO2S?Q!$L7$LQ;WfI!tC,!%@i$YfB!%=:&?RQ<{Q2LQ=0fMO!%<~1!+]o$?S!#`d$?S!$L1~!$L1,S?!-NA4!%=#^!%<m8;!$L@%<!%<m+f2!%<iR<!#hs$;f3f7f8p+02lp!-j7&np+02op+030p!-`C&Op!,cJ&Qp+03op!+~J%!+r}$Lp+05hp!&ex&lOOS?U!#i4-!s+$0i2m1q!s1$mi2n2H!#4+$ni2o2H!%24$oi2p2H!%9D$pi2q2H!%7s$qi2r1H!s1$r!$M4S!~F$V!$0&$!$M4Bx!$M41?W!#jX3yO4S?X!#jX-|Q8|g02n?S?Y!wO-g!%8f$WQ1aQ6r!+l3'!~e$Z!$P,'^!&DU+!&DR2!/MC-!$dmV`!#9W/=OO3S?[!#9W&?\!sdA?[Q5`Q4!-1z&O!&E>AQ1C!}:%f0Q1Jf0!$0M$?]O2S?^!}<$]Q4z!}<&126f!-k;+O1S?_!yD/S?`!v3I!utOKO3S?!-NL&S?b!uEF!uB+6gO2S?cO2S?d!u5'p,1SO1!u,1e!u,f!u#+MO3S?f!u;$c!#IZ'!u&E!wD&!y|$gQ4r!w7,!u$7hO<!$683vO2S?iQ7zO2S?jQ!$5z&!$5o$?i!#6[%!|+$l!$5o5|!$5o0}Q8{Q!{~1!s21aQ25Q1!+vi-!u2$m!|0+JQ!x~w|O3S?n!x~+o!x~O24O2S?pO2S?q!v|%Q!{$3r!u$e!xk&x!xkO?g!|t$!tc:s!x\+?jQ!#y$&>5Q?kO2!x86}O4eS?t!x;-~Q8zg02oZS?u!#xw+!x<0p+02j!$;P/!uv?!#I7O:yQ4[O7S?!#KD+:!/YUIS?w!t\&!#?U'0O2S?xf1O2S?y!s:&!s3$z!#=U37S?{f0!$ak/+041O3!v}1|!xb&!&~a`!-NS$w!xdB!#zi%3gO2!&~^&!s+$>S?}!z9I!wA:!$3|,!|]@!/^5$!%k;,6OO1O3S?~!#9$&8!zpE4{Q2PQ4|!++X+!sl$2S@0!#C5,!#8}0p+03I!%I|1@1Q?`O:!#>SMvO2!/X6$!'oC'!#>U>!&^C%2O3S@2!#>]+!|@4~O4eS@3!|@,81Q8yQ5]!s|'!#6`$!su'S@4Q@4O3eS@5!sq281!sq$6!sq-2Q8x!$'#/!1u+%!}'%5m!$'#&!$PY$!$%p%!$'#+!#4?e[Q97Q!#?%'!xME!tS%?]Q?]O3!#4B7!$'F%9@O2Q9B!s1%!z}`!#3@<!{4E!%s6+@7O7S@8!#U6e!#BO+@9!#BOF!#U$,!|OG2LQ?x!|R$z!0EJ$@:O2S@;!#L~/!1~p%@<O2S@=Q2MQ@<!#M%2!|r44!z^$>!ws/!#HHL?VQ1r!#H=Eu!#H=0!|^382!{k$?!{k-3Q8w!&e/K!#eCl!$^h$!%4_I!yd%!$df-@!$df,!tLV!#>H$!$\aI!$\H$!#@i+@A!yaE!s+$;!vp&!#>`$4tf0!#>_$4zf1O2O2S@!#W3+f!#C,%@CQ1Jf2!$W902!$W9&f1!#Aa$@DO2S@E!z,1!s+$;!#Em$!z7/2fO3S@F!#3+/!tE%>5!#Ec->!t$$G!yL63!#EX/87Q8v!#66/aQ1^Q7<Q7<f4!%]$&<Q!#4^'6{!#63n4`Q97!yP/!wN?S@H!tV+f0!tU%1!s>$If0!''S+!,JE$@J!#ID0Q9=Q7<!#6J'!s1$!#6J~!#6J:`!#4v/S@KO7S@L!{g+@L!#5/MMf0Q2`O2S@!#['%?zQ2Mf!%#{&S@N!#4p1@Jp+05`!#>^0!#V1Mb!#U~G86!#4gA7O4eS@O!zD-<Q8u!zD/!+Ge&Q6cft!zD&6c!zD-c!$AR,@P!'Dv&cO2S@QQ9=Q6c!$AR$@RQ9B!s4%Q>;Q6_!$>5$@SQ!$A7'6_!$A7/!sI+T!$A7$!s6+U!$A7,@VQ>B!sA,W!#f#-Q@U!#_A$@U!#e~0@XQ>F!s[,YQ!$@o-!s[%PQ@U!$@o0@ZQ>J!s[,[!$@=+@T!$@j-@\Q>M!sN,]!sN-UQ6_!sN,^Q@T!s=&1!$@eQ!$'Z,!$%vD!$#TZQ!#~aS!$PD%:O2S@_O3S@`Q97Q!#~S-@!#o|+!#lT~!#lTZ?1Q!#kv02:O2Q!#kb,@bQ!#dl~Q!#bn6!s+$m!s+$n!s+$o!s+$!vS%!#c/$r!#A&O6`!#3AE;!#bA1@c!#3D3<O4S@d!#:b->Q8t!#Y<>6_Q25Q!#Y'/!#b5~!#b5,!zN%!-vt&S@f!sdA@e!#b5`!{j%gO2S@hQ2MQ@g!#b5/!#XA2@iQ?rQ!#XG,!#]}'8!so$j!#]}$@k!#X]-1JQ@j!#]}$@l!#Xh68>O4eS@m!wg-?Q8sQ!#f}86_Q6rQ!#fq/@iQ?eQ!#_d,@k!#@i-@!tI$!$n458?!#@i0@Q8rQ!#Z%96_!#Z%$?|Q?}Q@1Q@i!#S$N8:!#S$;!#Ra>8@!v9$o!ts-AQ8q!#;@/!+[i/!s/+fs!#Qw&!s@+!#Q}'!sI'!#Bv2@HQ@I!#Pa6!si'!#Pg'!s7,!#AI^!#Oy,!#@UH@;Q!#@10Q!#Mi]6d!#3e?b!#?x?A!w^$p!w^-CQ8pQ!#Vw4C!sO$q!sO-DQ8o!x/0!+dA%Q6_fx!#@I&_!wu,6_!#Ggn@eQ97Q@e!#VtQ@gQ@g!#Vt=6_!y3+!s1$!y,j!#V$\!#6B,r!#6BF!#V$Q!#Uj3!#6H$sO2S@tQ2MQ@s!#Uj5!zm`]!#;TE9!#GoAD!zL$u!zL-FQ8n!zL0_Q1ZQ7;Q7;f6!#O5&;!zL-}!#3=8f0!&93+!#Mg%v!#Mg5;!'9|3ZO1S@w!#KE$x!#N&%;Q@x!#ika:y!$4FZ[!#NOF!&R>/:O1!$n:'S@yO7S@!$4;C:yQ@y!%3R$!#k8F!u~&?x!0>i%Mf1Q!2O;&LQ;>Q2Mf2!s8&!#C~97!%ND,@vO2Q@vp+01!'ol%4!zWY;b!%LV'Z!zW?E!zWBF!zW${!zW-JQ8mQ?Y!#~4'!#<z,2@!#B}+^!#B}c!#}QIc!#BBP!#}=+r!#}=-!#y+5@|!#B3;HO2S@}!#B3%~!#B32}!#B3$A0!#B37JO4eSA1!vp-KQ8l!vp,!vw'2@!#B-+^!#B-%|!#B-2~!#B--A0O2SA!tB7K!#B-0LQ8k!#B-,!t@,p+03!/@9&?wQ!#rm$!tg$p!,Z\$!v?0A3!sQ&!#rhfb!#;?A!#rh&W!#rh3A4!#[E_k!#Q[IcQ4dQ!#rUPsQ2PQ4tQ!#rE4!vq&3J!#Z`0SA5Q@|!#F>OH!#F>XL!zD$6!#qy0jQ!#q@/OQ8i!&@2/!'sJ+63O1!s0,f9!#:/%!sB,!#:6'!&Bt'!#[-,A7!#:@2!%\k'!}91A8Q9=!s|-9@O2SA9Q9B!s;0!#:1/!s%;!$`#$!$hV+V!s+$WQ;|O3SA:Q;n!$gY&A;!sS&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#4,$!$dDD!s$~!%]m:>a!%]h2=f9!%]h,A<f9!%<^%!$eE'<:f9!sZ0:U!sZ1!si0O4O4SA>!#6pC!#6e>!%P|'53O3SA?!$am/SA!%YO}=:!$b0%:`!&31$AAO3SA!%YO0Q=<O7SAC!tU}:q!%^V$ADQ!%^VR!&t''O7SA!%Y0w!tc%!%ZmI!vY%!tc0F!vV~!yO$<L!$jD&oO2SAGO3SAHQ!s-%I!voTAH!u2-!&64w!tc%!voP!tc0K!tc}!x#+!y%G!tc0L!tcD!~`@wQ5`QAG!~R+M!su`!#f@%!y'%7O2SAN!$_6'A!%A~&SAO!t3`!#X%$AN!su+P!u&a!#R%4i!#R%-AQ!#SJY>xQ<]O7SAR!#`o/!s$9!#piu7!#pQB!#d6$K!'k=$!%:C$AS!$&m+8!%BP$9!$&b'9!$Y]$ATf8O2SAUO2SAV!$[y&i!$]K,8O2O2SAW!$C_&:f:O2SAX!sn&:!%BY$AY!$]A%AZ!sk'qf<!t<+<!t<&[!&%R%SA\!$]5+<O2SA]!sP+=[O2SA^!$]8&A_!tH'D!sw1WO2SA`!$\}&Aa!%Bu+2Mf:Q2SO2SAbQ!%^E'!t5$cfD!#V_%SQ2Mf!$4U&SAd!#Vb1!s+_!#tFZ!%]x=!$Ya=!%CV'!#J&'f2!%CTSd!%CY$!$/|/!#Y&L=4!$%LHN!#u11Ae!#Mu3OO4SAf!#Sz-QQ8h!#Kn2!$7;T!#A7E!#^|9!0x?A5!'2<$!'2w'AgO7SA!#}WJ`Q97!$m+,Ai!#3FO!~t-AS!0vN&!0qu$O2SAj!wK%f2f3O3SAk!ze@7f0!|7%!#Q+$2!yj75eO5SAl!y;/!xV'!#Z}$NO2!s1'PO2O3SAm!xP4Q!#YI0TQ8g!#Zb46r!#Zb3!#^O^b!wMA?a!#^OWdQ2MQ?c!#^ODAn!#\m1!#^O+RO2SAo!#^O$Ap!$X[1Ao!#^O%q!#^O7T!vh1UQ8f!#b>96r!#b>3An!#`31Ap!#_u-!tA:U!tA1VQ8e!#^N56r!#^N$A3QA4QA5QAn!#Z9OR!#Z9XV!tk11Q8d!#Z60ZQ8c!#af5;!z&o!$$oI!z&R!$$[+!z&Dr!z&<XO2SAs!z&&t!z&3s!z&&u!xg8Z!vz1[Q8b!#iB:;!z&5r!z&3t!z&0!tA9[!tA1\Q8a!#eR6;!z&3r!z&PX!z&Y\!z&4`!z&1!+3a'!#t:/!+T'/!s/+f7!#a=%!s@+!#CY'!sI+!#tR:!&zV'!#tI3!ss+!#zf&!s7-!#<?'!&zYP!%J5'!%J+-;nO3SAvO3SAw!#a@'x!#Zz&!s/\!#[X8!#Z@1!%om,>af8Q<@!#YB$y!#>NB!&`ZD!&]0D!%2tD!&Y[D!&Y-D!%1rf!#4Z9<\Q<YO7SA!%kfC!&TgD!%0#}>x!%2r0!#N8~!#N8,!$?oQ!#50$=_f7O2Q=SO2SA{!#7%+1Kf6f5O2SA|f5!&-6-QA|!#C4$}!sS07f6O2SA~!s,$B0!sV+iQA~!sV$B!1BZ&3Q=U!&OC%SB!sK$?;!s4&3!sY$u!s4&4!%%k%!s3$5Q2Lf?Q2Pf<!%%b&B6!$+0'f8O2SB7!'?`$!t4$;f:O2Q;GO2SB8Q;SQ2LQAcfEO2Q!#MR~!#MRE!%$T2=3Q3bQ!1=f%OO2SB9!$UU+!#M`H!&Mb-f!#MS'!&MS@5!%j=2G!#76-!#MbO6g!#MbE^!$#fA_O4eg030oSB:!#:2$O2SB;O6!s$gg031PSB<!t@/!+HB%cQ92O3O4SB=eQB=g032WSB>!sB$!tp'5Q;aO3SB!+Ok&8_Q!+I11!+IC+!+Ip&!+J5'!sJ,!+K0'!+K]&!+Kz'!+Le'!+M8+!s\+!+M}'!+NR&!+No'!+OX'!+P''!+PN'!+Q$+!+QK&!+Qx'!+R='!+Rh'!+S\'!+T?'!+T\'!+Kb+!+U[%Q!+V0+!+VM'!+W,'p!s/'!+Xc'!+Yr%Q7c!#?E&O3O3SB@O3!s$cSBAf0O4Q!xD+5Q;aQBAO4SBBeQBBg033eSB!#@$$=!+cw%8!3M9&cQ1wO3O2SBDQ1z!+z~$!sO8{!sO+E!3bK,SBF!sX<~!sX+GQ20O3SBH!sR;23!sR+IQ26O3SBJ!sR<9!sR+KQ2<O3SBL!sR<>!sR+MQ1y!{[$!u,%N!sY<?!sY+OQ2AO3SBP!sR<C!sR+QQ2FO3SBR!sR<H!sR+SQ2KO3SBTQ4MO2SBUO2SBVO2SBWO2SBXO2SBYO2SBZO2SB[O2!%v#$BCQBFQB[!$r4$BCQBHQBZp+05l!s4$JQBYp+05k!s4$LQB!+s|$!s4$NQBWp+05i!s4$PQBVp+05h!s4$RQBUp+05g!s4$TQ4Mp+05fQ1w!%[;&!s$,!uT,BDQ1yQ!'F8'8!'F8b4!s@'!+iD-9;O!+i\-!#G/&!#8F'!sD+@v!s/'JQ!'F\-5!'F\IB\Q7jO2O!,q_,=Q!{P$Q;`QB\Q7d!sD4G!sD-w!sD4I!sD-!+_z'!+p\$B]!sT4K!sT,8W!sD4M!sD-P!sD4O!sD-G!sD4Q!tV08H!+a:$B^!sO4S!sO1X!sO&_!sO&4MO2!s$3SB`eQB`eg034@QB\!xw%30Q5hQ1Cg035HSBaO2SBbQ!0Xz$BaQ1cQ7jO!x]$!s=0{Q7d!s=6~Q7w!s=523QB]!s=69Q8W!s=6>Q8P!s=6?Q8G!s=6CQB^!s=6HQB_O4Q31QBb!$%&6SBcO3SBdeSBeQBdQBCQ2LQ3TQ2M!{w$1!1fPR!s%~!s%0!1fcHSBfO1SBg!sPE!s$?SBhO1SBiO2SBjO2SBkQ2!2C;-QO2SBlQ2MQ1QQ!sM%mO2SBn!sM&45!vm$!#3S%5uO2SBoO2SBp!sG&3d!sc$!#3f&!si%qO2SBr!t8/!~{%2SBsQ2M!s3$Q1LQ!uY%tO2SB!t$$v!tk1!+vg@6!uX$2SBwO1SBxO2SByO2SBzQ2MQBy!xn&B!//U$B{O2SB|O2SB}!t34!#5>06!s|%~O2SC0!sr$~Q!se$C1O2SC2!se0!$L&'!t\$SC3O2SC4Q2MQC3!uX$gO1SC5O2SC6O2SC7!sd1]!sd18O2SC9!sd$8!tB&:O2SC;!s\1Q!tu,C<Q2M!s8,Q!vk$C=O2SC>!wh'`Q2M!u[,!wh$C?O2SC@!#;W$CAO2SCBO2SCCO2SCDO2SCEO2SCFO2SCGO2SCHO2SCIO2SCJQBCQ3TQBj!$Bg;H!$Bg0!$NPa!$N-ZcQ!%+{/CKO7SCL!#n0K!,7H'!vO%!'-2'CN!$N8O!1lm&4r!%+H$COO2SCP!$NH$!t%%Q!#O=37f0!1qu%!vm6O4SCRQBCQBnQCI!s/$lQBm!#r[3!#]&&AvQ:OO2!#[q+SCS!#[f1!%t$&!&n#;~O4SCTf2!$6K-SCU!#\,C!'2ow!'2d$!$70'<L!$$H+CVQ4gO7SCW!xVI!$&7$=I!sf+X!#s`Z!#V3$!}I$Y!}a&4vQ1Kf1f2O2SCZO2f!~{$!+bE'Kf2!&[_$C\!$T&;!#s{+4;p!2X_&p+03kp+03l!1k,1!|v~!|v>`!|v0O7SC]!wCI=IQ5`Q!|h+!|eWf0!2SL&C^!wI$Kf1!vs&_!|l$!|i9P!vf'4L!$PB1C`O4!|a$pQCHQBCQ45QBo!#5@147!,EM'+03m!#5D~!#5DK!wL$!0fs'!%m1-!#5>D!0`q'!wIZ46O!&dg$f!0fC$!w;845!vS>O4SCa!w>$rQCGQBCQ3dQBq!#9X2!%I004!w?~!w?/@!{;$b!vp+!#8PV@:O2SCcQ!#8;:d!uP?O4SCd!v<$vQCF!s/$sQBu!ugz!#6-A5`!%5]-[!z$-!%O+J!v6+!$39%0!&Q[%!%Nq6!$bZ'7!#@s%8!#A,$e!s:$p+05h!}x3f!$SuD!#qf1>Q!s+$R!td$[O2SCgQ;kO3QAv!#q`&Ch!s[&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!$Sz~!$Sza!#Cn3PQ1Cf4O2SCiO4f8!sG&=9f8!'2k2>a!sE+<>!+VS0O4!#4%Y<!$jpA:!$EN49O!$EN,Cj!&%ID!$RzD!$QQD!$P6D!$NLD!$M1D!$KnD!$KAgAN!&9W$!$K6/C!&9SC!$Ja-!#M`KtO2!t0+l!#z8~!#z8%!#8Q=2Lf8!$uS$!-bj$!$I;+7Q<c!#yq%<g!&d^-!$IM%AT!&dT+!&dJ$?7!$I6%Cm!sT'l!&#N&?;!'Kp&Cn!$I&+!sC'?!$Hx&CoQ<vQB5!tR&9!tM$;AO2Q!&&$&Bt!#JD3!s+S!#y+Uf0Q6f!$GRR8!#xp$7fw!$G942kp!%zE-3k!$G>,!&cq/!#HV%}QCE!s/$zQB|Q9TQBwO1SCp!#M\%BxO2SCqQ9WQ9XQ9ZQ9]Q9^Q9`Q9bQ9eQ9hQ9iQ9jQ9kQ9lQ9mQ9nQ9oQ9pQ9qQ9rQ9sQ9tQ9uQ9vQ9wQ9xQ9yQ9zQ9{Q9|Q9}Q9~Q:0Q:1Q:2Q:3Q:4Q:9Q:;Q:<Q:=Q:>Q:@Q:AQ:BQ:CQ!+zT,!z;?!s%+!#8t$:FQ:N!#?N%!&|H&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#?N~!#?Ng!#>l%=f;!&Qs,;!$l$+!s=-SCs!+pO5!+oi&:Yf6!#?W0!#]P9!t'+V!t'/O4SCt!+p;3!''S$SCu!#@OF!+o?D!'b`D!+n=D!+imD!+h9D!+fvD!+d|D!+caD!+bFD!+af[:yQ!'eM/!sdR}Q>y!sd\;1Q:~!sdE!'Fi~8Q;2!'hC-:!#Am6!#Ay{!%V0-M!#B3%B!$=E,B!'hKK!s%+?0Q!+YD$<f3!#B<'??!$bT&A[f;!#AH$v!#Ae&u!&@5&?A!sB'w!$LP&`!sB+Ef<!sB%x!sz'H!+YZ&;C!&@c&Cy!$>=/=f<O2SCzf<O2!sS'?KQCz!sS%!$??0>f=O2SC|!s,%}!t'+FQC!$?B$C~!#g+%>O2SD0Q2LQ?0!'e|&;W!&@a&<|!&@a,@!sm$!'ex,AO2SD1!#Xk+AO2!&@h$!%Cy&@!sI%!&@W~!&@W%!#D`W!+VI4!'en>!#t{&O!+VC-u!+VCUO!#EI$N!#xv5!0$w%O1SD!1uf,fGfHp!+V+%!+Uz;3Dp!/ur&Gp!/ce&_p!+Uz&<p+06?OO!#F5,Q!s+$!+V9$S!s+$T!s+$!%]N$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!%Lc$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!2jl$i!s+$j!#^E;!#>q$:FQAw!#rx1!#=S7!#Uu,!#;w1!s6%Ci!'a=2!#<|+PQ1Cf3O2SD4!sV+!sf3<<!sf1SD5!#<qG!'xSDc!#6sY!&UI97O6SD6Q:{!#j|J!+kf%!#RZ${O2SD7!#R]&D!#7Td!#R=6;!'/S'Jf2f3!%we$4f5O2O3Q2Lf7!#3}%!s>$5f6O2SD9!+da,MQ1Jf3f4O2!u#$!~rX7f0Q3l!+aB%!$%V'!019$D:!}W6!0<J%SD;O1SD!3/O,!3=f&21p+040O!|q%!#P-/C2QCD!s/$0QC1!$Yf1!#:-8!{e+;o!#N2$D=!s:&!s/]!$Y<G!|]A6QCi!#FI=6QD4O4!,79+!|I%9!#G/-f6Q<<!#_gH!$Z6~!$Z6,!$Y$[X!}:;8O6SD>!&c@\!+0d;9O6SD?!+0d^!+1J]<_Q<]!sdE!#Jr,!#D66!#D$c!#CbT!#^s'4!$~h$D@f5!#@j'5!%#u$DAf4!#_H/!'_w$3O2SDBf3O2!'_30gO2QDB!sW45f4O2SDCf4!sW,=_QDC!#4g'P!tI%!$&Y&A~O2!%&?$LQ?0!#E5$LQ;?f>!s0&=!+v#&2N!#`i&!#B@$9f:O2SDD!#B@]!#AnH!#AP8!+$%'4;!$YH:!#_L&!$Y9/i!#_D'!#_?'3lp!0SW&8p+04H!#_N5!#62-!xP6!#621!'4A%R!#uq,DE!#5_&!s/\!#6=A!+MXD!$h6~!$h6~!$h6X!$goE!$g'Z;8!#480D!#3l3O!$g#z!z@AA{QA}QB1QB2QB3QB4QB5QB6Q2PQDDQ=a!~3%=c!,#/$MQ1Jf:f;O2SDF!#@Y<!~/s!$d_5f0QCeQ!$dKD!$$r%!~8GKp!1V,&M!~G0!#je$hOD!#A]57QCC!s/$4QC6!3[6$!$+l`!%h8-!#r^JC5!#r^'!$30UMf0!%hI'Mf1!st$!wf4!$+_-D:O2QD:p+05f!$/w3DG!v,$;QCB!s/$9QC:!$3512M!$H/+!#F=%HQ2`O2QDHp+05c!$3F~!$3F-K!$75P!#K+'!$3mUM!v|'!|B0!v|1Q2NQDH!u};O4SDI!vq$>QCA!s/$<QC=!$0cD1!%]Z<=oO3SDJ!%]Z,DK!#95&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!#p6~!#p6U!%\?D!%AKD!$-S~!$-S~!$-SX!%R'D!%QVD!%P0,:yO!#@s~!#@s$!%P-HASQAVQAWQAZQA\QA_Q!%MG/LQ=cfCO2SDLQ;=!#@`a!#@fZ!%Ls+Ce!$+GZ!$Bj+f5!$+QO!#@o$E!#9f-!#LA$!#@t$@Q4MQBCQ3`QC?!$Is2b!#B2-48!$C}1DM!#LwV<1Q!%6L+DN!#3l&!s/\!#LwA!%6/~!%6/~!%6/z!#LwD!%5Ff!#32,CN!#32~!#32%!#M#`!#32$DLQ2Mf;!$Wj0!#3/~!#3/4!#LoQ!#3%2!#Lo[!#3'6O4!${e7O!${i%!$j9&g036PSDO!${k%9!${kb5!s@&B!,Bt&B~!s/&C3!s/'8Q!${G-6!${GIDPQ7[O2SD!-AX%D!$q4$O!$mt0DOQDPQ7\O2SD!-:[%DR!sO>]O2SD!';6%DSQ5u!sO;^O2SDT!sO&T!sx>`O2SD!&[m%DU!$CH$!sO8aO2SD!5a:%DVQB{!sO;eO2SDW!sO&W!sO=84O2SDX!sO&X!#Q3$!sO85O2SD!,S}%DY!sx>MO2SDZ!sO&Z!uC=8!vf$!2H]%D[!v='!$}%6O2O2SD\eQD\eg037TQDPQ!$}$$5[Q1CO2SD]Q5k!-L>%7!ss$4SD^Q30Q!s@0\!s@&_!s@4]Q5uO4SD`!s@4^!sZ&a!s@4`QBtO4SDb!s@4aQB{O4SDc!s@4e!s@&d!s@384QC5O4SDe!s@45!sZ&f!s@4M!tP&g!s@4]!u+&hQ31QD]O1SDi!|@7O3SDjO2SDkeQD!#X>%eQ4Meg038]!~B&:!~Bc6!s@'!$yd@!13Y'!%/H=7!sD-!#v7'!s_$!s;']!s;7Q!s8&!#3?FQDiO2SDleSDmQDlQBCg039fSDn!%9E%9!v6&;!v6c7!v67D<!uu>8!uu-D!-tA&DH!u]08!#5vJoQ5kg03:nSDpQ2}Q7oQ33O4SDqO4SDrQ2LQ!uj-!sU$Q!sP&m!sP&sO4SDt!sP?l!sP&!|m$v!sP?{!sP&wO4SDx!sP>8=!sP&yO4SDz!sP?I!sP&!|O$|!sP?S!sP&}O4SD~!sP?Y!sP%E0O4SE1!uH?!-rQ&2:O3SE2Q4nO4SE!sc$4!s^B!-tg$TO3SE5!s^&6O4SE7!t>D1T!-si$E8!s^&9O4SE:!tvE:!%1E&}O1O1SE;O3SE<!sk&=O4SE>!u'D!tK+?!s^&@O4SEA!%%;$EBO2SECO2SEDO2SEEO2SEFO2SEGO2SEHO2SEIO2SEJO2SEKO2SELO2QBCQ9_Q2PQ?m!&u8$EM!#a~a!':u,!$zYE!&~_+E!$nTP!';3&Q@!ue$O!#DW37!$q#46O3SEP!#N5/EQ!ueb!$pf,!ue@!'%s$!&z-+ER!uePCcQ2PQ@C!wk&S!ue9d!ue5T!#E]1!#>i'!%cb$Do!+</$EU!'%Z$EVO2SEWQ!#{>$EU!'%z$!tC%XO2eg03<4SEY!s_$oO2eQ2}p-0Q6n!zi&DqO3g03=9SEZ!{2/6l!sG-SE[O4Q!sl%E[O2!//g0eQDreSE\QBCQDtQELQB!-S>&6rO2SE]!zo$Z!te&^!zo~!zo6a!#iSV!zl+1Jf1!',}%SE_!x49!%3N'JO3SE`!x//!zkc!#^<+!z>SPQ!z3;T!t}0a!|m1b!z19dO2SEc!'0~/QEc!z'/dO2e!y8&7m!y~7sO3Q!yy;sO3SEe!yy,e!yy6te!yv$vQEK!yv,1UO2SEf!t`&1QQ7k!t`+g!#mY2!%3M,!%2if!%1jQ!+jy'EhO!%1jYCYQ!%1E+JQC\!+eP%!#T%?!%1C5mp+03n!%1Co!%0RKJ!#6U/!{:Q^!xV&C_!xV,!{J9!%0?+N!#`F1Ei!{H9jO2SEj!vo&!{H'j!t6,O2SEk!{H+lO2SEl!{K5u!{K>uO3SEm!{K,m!{K3SEneQDv!{N%xQEJ!{N-mO2SEo!{N'fQ7z!{N+pQ9TQD;O1SEq!sU&D<O2SEr!$ht~!$htVQ!#\{'!yw4!$?K,!$?n0!$^u&D4f3!$I+-!s4/!+cz;!s6-~!#Z\$SEs!#|GC!s=:!~BE>i!%,~&!#3AA!srF!$yl/!6DZ&O3SEt!t23:yO8SEuO8SE!'{fD!#~s8>uQ56!$?4^!$@s96O6SEwO7SE!$_t+>|O8O8SEy!#d4S!#cn9!#=?'2!}t'9\Q;>!~w%SE!%1[%!~R+f3O2SE{!+[K$LQE{!$=t&!sk%3!%~u$!#6R/SE|!#c^?!#c@+!$VP$!#c@-Q1ff3p+04Mp+04aO8!#4<,!$Tk~!$TkR><Q>AQ>CQ>EQ>GQ>IQ>KQ>LQ>NQ!+T_1@SQ@VQ@WQ@XQ@YQ@ZQ@[Q@\Q@]Q!';J1>;Q2!+WB$SE}!'>V+2@Q!'>V-!sI+~!'>V$!s6'F0!'>V,F1Q>B!sA,2!'>V/F0!#^y$F0!'>V0F3Q>F!s[,4!'>V/!s[%PQF0!'>V0F5Q>J!s[,6!'>-+E~!'>V-F7Q>M!sN,8!sN,F0Q2@!sN,9QE~!s=&!v2%6W!sZ&:!'Ab,W!v20!sI+;!'Ab%!s6'<!v2/=Q>B!sA,>!v21<!v2&<!v22?Q>F!s[,@!v21!$dC%F<!v22AQ>J!s[,B!ub-;!v20CQ>M!sN,D!sN-<Q6W!sN,EQF;!s=&!y>&5!sZ&F!y>-5!y>1!sI'G!y>&!s6'H!v2/I!y>$!sA'J!v21H!v2&H!v22K!y>$!s['L!v21H!v2&H!v22M!y>$!s['!+^,,FG!v20O!y>$!sN'P!sN-HQ2!'?q+FQQFG!s=&!y>&L!sZ&R!y>-L!y>1!sI'S!y>&!s6'T!v2/U!y>$!sA'V!v21!#k\%FT!v22W!y>$!s['X!v21T!v2&T!v22Y!y>$!s['Z!ub-S!v20[!y>$!sN'\!sN-TQ6L!sN,]QFS!s=&!v2&F!sZ&^!v2-F!v21!sI'_!v2&!s6'`!v2/a!v2$!sA'b!v21`!v2&`!v22c!v2$!s['d!v21`!v2&`!v22e!v2$!s['f!ub-_!v20g!v2$!sN'h!sN-`Q6F!sN,iQF_!s=&!|J&;!sZ&j!|J-;!|J1!sI'k!|J&!s6'l!v2/m!|J$!sA'n!v21l!v2&l!v22o!|J$!s['p!v21l!v2&l!v22q!|J$!s['r!ub-k!v20s!|J$!sN't!sN-lQ2;!sN,uQFk!s=&1!+gy`!+^&'A:!$Q3+>SO3SFvO!+]\'Fw!s^&!s/]!$'A8SFx!#G;'!+Ri[!+R<D>eQ<`O7O8SF!'2^C!+NwD!+JHD!+Grf!+GED!+Fp~!+Fp+!#G+:bQ<Y!#GjD!$,7f>!$LzJ!+C+'!,DQ$zO2!%Ao$!#c]+Fz!$,o0SF{O8SF|!s4'}O!+BY~!+BY]?0f;!#3V+~Q?6Q!%@\$!,eQ$AY!%@U%!%@R+!&cC%?=!%@R&G0!sP$^!+>Q$!,cs$?I!&;]$G1Q!$`r$<O2SG2Q2LfDQ2Pf>!sE&!-YO%1J!+@1$Q2Yf=!%T:$G!&L0%2Nf=O2SG5!#5e%!s6%fH!s_+=!#Ts+!u=%!s+MSG6!s;77!s;2!$0RT!+=^C7!',}%7!/rI$G8QB9Q2Mfc!#7I$G9fc!$=;Q7!/oR$71fdfhfip!2R]&fp+03gp!,bU%!-RW$Gp+04ep!145%6^p+06_p+06bOJSG!'YV$!#[/%i2s2r!-NE$si2t2q!s2%ti2u3H!-P>%ui2v3H!-P]%vi2w3H!-P|%wi2x3H!-QC%xi2y3H!-Qb%yi2z2r!s?%zi2{2q!s2%{i2|3H!-RA%|i2}3H!-R`%}i2~3H!-S#%~i303H!-SF$30i313H!u$%31i322r!t3$32i332q!s2%3i343H!-TD$34i353H2!u$$35i363H2!u$$36i373H2!t[$37i383H!}]%38i392r!tg$39i3:2q!s2%:i3;3H!~0%3;i3<3H2!u$$3<i3=3H2!u$$3=i3>3H!']M$3>i3?3H1!u$%?i3@2r!sY%@i3A2q!s2%Ai3B3H1!u$%Bi3C3H1!u$%Ci3D3H1!u$%Di3E3H1!u$%Ei3F3H1!u$%Fi3G2r!tM%Gi3H2q!s2%Hi3I3H1!u$%Ii3J3H1!tA%Ji3K3H1!sM%Ki3L3H1!u$%Li3M2H!u#%Mi3N2!-So$3Ni3O2q!s2%Oi3P2H!t~%Pi3Q2H!t}%Qi3R2H!t|%Ri3S2H!t{%Si3T2H!tz%!#T`$!'`cH!#bW7vO2SG;!#Vt%!~y%QG;!~z,O2SG<!#bW'{O2SG=!#bW4w!#bW=wO3SG>!#bW'G>!#bW3G?eQDx!#bW$zQEI!#qw,cO2SG@!tf&6b!#bW,GAQEqQ!#bD~!#bDr!#a2~@`!#_~2EuO8SGB!s6,!#^0v2:O2SGCO2Q!#^#'!#]C^6bf5!#]C~!#]Ci!#\qLE}QF1QF2QF3QF4QF5QF6QF7QF8Q!#Z71F:QF=QF>QF?QF@QFAQFBQFCQFDQ!#WU1FFQFIQFJQFKQFLQFMQFNQFOQFPQ!#Ts1FRQFUQFVQFWQFXQFYQFZQF[QF\Q!#R91F^QFaQFbQFcQFdQFeQFfQFgQFhQ!#OW1FjQFmQFnQFoQFpQFqQFrQFsQFtQ!#Lu1!#`aL!#MGO!#KhO!#J}D!'sI,!#ED~!#EDZF~Q@bQ!#B9~Q!#@G0!s+$s!s+$!3vM$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#?N%!#;]$!#;p$!#<'$!#:Z$!#:l$!#:~$!#;8$!#;J$!#;t$!tX$3;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$!#<db8:O2SGD!#<d1D!#<d0E!#<d&8=O2SGF!#<d4y!#<d=yO3SGG!#<d+G!#<d4HeQDz!#<d$|QEH!#<d+2EO2SGI!tf&2!tf-SGJ!#<d~!#<dY!|:&!#w|8!#w'&!s632QCT!%8JF!#=&\!'?p%p!+\3$GK!#=88L!#UGZ_Q4g!st-!#u/$!$'^V@=Q!#tU-;>!/'>+!#u-%!#tA3!#413!$3P+Q2DfF!#=V$!$'h-!#=V~!#=VR!#=+L!#>$L!#=V~!#=V~!#=V~!#=V7!#cwDK!#cw$GM!#cw+G!$g\&!s/]!#cw9GO!#?5o!#^q:!'69IGK!+4Q2G!$i6C!,2GD!,-4D!#dO,!#_c'GQ!#AE~!#AE[!+5h-8!+z`$!+5h+Q?9QCnQCoQ!#]98R!#]9~Q!#\}$!#\shbp!3/+&f!#\sN!#6Y$!#CR~!#CR~!#CR~!#CR{HO2SGT!#CR1T!#CR0U!#CR'IO2SGV!#CR4{!#CR={O3SGW!#CR+W!#CR4XeQD|!#CR$~QEG!$<i,!2\m$r!/x`$GY!'5f$GZ!ty,Y!ty,!#CblY!tA'QE]!/ym+GY!#?,0!#Yp~!#Yp~!#Yp-!#Cl+KO3SG[!#Cl6!#Y{uE_!#YihGYf=p!2BO&b!#Yi~!#YiWg!s+$!$84';Q6rQ6EO2!$&],r!$&]0!sF%SG\!$&]%!s6']!$#Q+Q>B!sn,!$#K,G]O2Q2MQG]!$#K/Q>F!sU,!$#E,!sU%PQG]!$#E/Q>J!sU,!#~o&G\!$#?,Q>M!sH6]Q6r!sH+G\!s:&!#E[O!#\]~!#\]~!#\]~!#\]a!#F,2!,eJ&DJQ!#Ew/!,]j&!s/]!%/3A!#Et~!#EtJ[!#Et1!#Eq~!#Eq6{O!%,Yx!#Ent6g!#En92PQ?!,<w$SG_Q2PQA`!#~?$=`Q2LfCQ2Pf=!-bk&!':3-G!#}P'<!#}P\!s+>!#}Dv8!#}D%9O1O2!#}A%jQ6EO2fj!#GIR9!#GI$8fkfofpp!3I{&l!$[X&!#mK$Np+04lp+04mp+06ep+06fp+06iOI!y7$!#}6&3U2r!#F#$Ui3V2q!s2%Vi3W3H!/ML$3Wi3X3H!/Mk$3Xi3Y3H!/N2$3Yi3Z3H!/NQ$3Zi3[3H!#Fh%!#;>$!#HB~!#HB~!#HB~!#HBoRO2SG`!#HB1`!#HB-!#H?'S!$fL6}!#H<=}O3SGa!#H<+a!$fL5~eQBCQE1QEF!#de,J!tZ+2I!#G{v!#GS^CQ:E!#GY$!#GS~!#GSK@_O3SGb!#GS~!#GS,@t!#GSh2If2!#z>~!#z>i!#AkL!#E1~!#E1~!#E1f!#D_y!#b/~!#b/Ub!#C9:!#`m~!#`mk!+oW1Q!#`O~Q!#^{~!#^{~!#^{~!#^{~Do!'l+$Gc!#=_1c!#=_7Y!#=_5E0!#=_<E0O3SGd!#=_+d!#=_4E1!#=_$4QEEQ!'?x$!%3f$6_!#`J'e!u-'!-~&$SGfQ!6&V%3>=SGg!tK+26!'X+$4nO3SGhO2SGi!%YL%!$z3W!+dODEN!~\A@e!$zM0!+czMEOQ2P!+ce8!,:Q16O2SGj!sl$!|I&SGkQBCQGfQG!/h%&!ut3!#|t%!uy,!$|d?|Q4dQ@!+C>&!u9;QGf!+Tz1Glg03?=SGm!wk,5Q1^Q!%6F~!%6F/!#A#$?nQ6kO3SGn!$~}]c!|,&@D!#\$$!$~}8Q!%6A0SG!'/t&5Wg03@LSGp!1#M'!1Ms$!2O|+!#^g$q!1Mx+GpQ3mQ2Pg03@fSGr!s`,!4lE,!0rU'!xSa5aQ4dQ!1MqDGq!xS'SGs!4sS'GtQ!1Ll'25Q!1LW,1JQ25Q9>O2SGu!~0%vfAf1g03AHSGw!s[-oQ1<f1O2SGxO2SGyQ2MQGxQGuO2SGzO2Q2LQ!s<+1!$j\'!s{%{Q9JQGyQGz!sJ3!0v=,6EO1SG|O2SG}O2Q9KQGyO1!0{C=9L!tP$x!,48%!tg%~QGuQG}!0y/81JQ!0zoDJ!sS&!0y/41J!0y/8SH0Q25Q25!5-:&5O2Q9>QG|Q9R!0x:$f0O4SH1QG{Q9T!%O72!3Vz%SH2O1SH3!#8W%3mQ!s7%4O2SH5!$2t~!$2tP!v/&!{84!,FfDY!#M2T?!~u$!-e`I53Q5`QG!%E_&O7SH6!#8vB!#4Q@`!tL0SH!tOH!,,c,SH!#DwI!vs&!}#%?p!+Bs$Mf1Q1JQ?p!#4,$H!+Ah$H:!sM%!'Bn%H;!&y3$4!&[A$H<!#D/4f0!}w&KO2SH!,$\+fIO3SH!+w7-!#Ni~!#NiQi3\3Hx!#DL$\!}#&!1Yn%O8!%eE,!%Fa-2:O2SH?!#=/%Q2LQ!#?x&Q!#?s,1yQEVO1g03AoSH@Q1KQ2:!0$&%!#@2%!vi%Ae!#Aw1E2O4SHB!#BJ43!#BJ=3O3SHC!#BJ'HC!#zA3HDeQE4!#BM$7QED!#BM%:D!~i$@!#BM&HE!#77&!-#E$SHF!uS52<!#BH,HGO2SHH!#BH^!&K+<CKO7SHI!|oC!,#cB?[!#BgU!,H\$COO2SHJQ2LQ@tQ2P!,VE:!%FU+2SHK!sr$!#>B&HLQBCQHFQHG!#Bmf@!%CX$O!#=@BHF!#Bm1HMQ!#Bh-!1`W$!%L{j@r!#B,HSHN!t=&?yQ@t!#Ax4SHOQ!%L50SHP!%L8l!#D]E@e!#D]$HQ!#D]]P!#D]&s!#D]@!%Lp0HRQ!#B%/;!#B%2;!#B%$HS!}d%Tp+05Df1Q!#B#+;!#@4$HU!#A;%HSO2SHV!#4Y$!s<+1!$|/'!so%WQ9JQHUQHV!sJ3G|O2SHX!#Ae$HU!#AeHG~QHSQHX!#AZ_H0Q2;Q2;!#A%&;!#A%9YQHWQH3Q!#@O~!#@O~!#@Oc!#Pv$!#?%,Z!#?%FHQ!#?%,[!#6aB!#?}I!+Dq+SH\!#?}U@gf1O2SH]!#@$'@g!#@$%^!zh%_!{-$!#?w&t!s;%`!#?w7H=p,1S!#?h$!|v/!#?h~!#?hQp!#?aB!#ZP'E!1<0%HbO2SH!#QD&Ec!#==%d!#?w,!#=J61yQHbO1Q!#?r$1T!,2o%!#?r/e!#?r35O4SHf!#?r46!#?r=6O3SHg!#?r+g!#?r4heQE7!#?r$:QEC!#?r&?QEMO2SHi!uo&!%i9$2SHj!uF56z!#?j-kO2SHl!#[4~WQ@9QERO7SHm!#ZeL@=QESO2SHn!z_/Q!#ZN1HoQBCQHjQHk!#ZNgOQ4dQ=M!#>_Cj!#>_2p!#>_-!,gY$!#>_l9!#>_Jq!#>_,=!#>_6rQ!%k^1Hs!#\>~!#\>4[!#>_%t!%/50Hu!#\AY<!#>b+SHv!#\DDHw!#>e/1a!#>e11a!#>e%x!~7%yfA!#>b-1a!#>b%z!#>b&!s4${!#3D%z!#>>+!-|>%!sl%|Q9JQHzQH{!sJ3!#>b$!#YI%Hz!#>bLxQH}!#>bb1aQ1a!/%}&a!#>b9~QH|!#>b~!#>b~!#>bg!#Lq$!#X3OHt!#=c+I!0q5+!#VmX]!#Vm0!$C%$SI!+g<$I2Q!#VR6Q!#V6~!#V6^p!#=LLU!#=6$I3O2QEX!|p&j!#=67I3!#=6+r!+n{%SI4!#=9-I5!#=938O4SI6!#=949!#=9=9O3SI7!#=9'I7!#=93I8eQE:!#=9$>QEB!#=9&:!#4a%!$8L'E;!#s1'SI9!ur':!s>$SI:!#=O5|!,KK$4nO3SI!sL$<!#=O~!#UtD!%@71!u0%=!%@:1!#qsN!#V#$1Jf!v=0!#>@>I>QBCQI:QI;!#UylI=!#>@BI:!#>@1I?!#>@-!,Vd$!t^%HNQHO!#<f2I@!#<f~!#<f3@!15T%IA!#q~fsQ2[O!#q~JIB!#q~'Q!#qy-!$Z#&!3Bw&[O2SIC!#qy4Q!#qt9ZQ2!1ei&!sb%D!#r#h54!xjDC!xj'SIE!#r#'IF!#?=+6_!#?=16_Q@wO2SI!'DM$IH!#?=06_!#?=$II!#>[%IGO2SI!0sP%!s<+!so%!-]%$O2SIKQ9JQIIQIJ!sJ3!#>w-[O1SILO2SIM!#?M$II!#?MKIGQIM!#?Mb6_Q6_!-#x&_O2Q@wQILQ!1kCM9Q!x^&IDO<!#@',INQIK!#@'~!#@'~!#@'J!#W:HI!/R&,IO!#?Y]!#V?0!|i%P!z-%Q!#?R~!#?R~!#?R?H!1%X'QEU!#9m-!}2$:!#Ug8?!#?W'E;!#Ug5IR!#?T3<O4SIS!#?T4=!#?T==O3SIT!#?T+T!#?T4UeQE>!#?T$A!&c\%2LQ9[QE^O2SIV!#Al:2A!#U\,IWO2SIX!#?3^!#n%,!#U=HHJQ!#U21!#lk1IY!#U2%IWQ!#Sf0!,Y7$!#<L%qQHr!#im2IZ!#iml!#QQRPQ!#Q>8!#h}0I[!#h}0@!#h}2@!#Q>$I\!yf%]!#h}4@!#9&%^!#9&&\O2SI_!zv&^!#8^+!%uB%!so%`Q9JQI^QI_!sJ3G|O2SIa!#8r%^!#8rL\QIa!#h}c@Q2@!#=e&@!#QA8IbQI`!#8<~!#8<~!#8<3!#O~-!#fnPI2Q!#f56Q!#f$~!#f$~!#f$%HdO2QEd!#OO?HdO1Q!#O?1c!#6i3?O4SId!#6i4@!#6i=@O3SI!&?q+I!&?q3SIfeQEAe!&gG;O4O4g03BOSIg!t2/!&`4$!t5$O2SIhQDqQ30QIhQDs!s/'u!s/'w!s/'y!s/'{!s/'}!s/&E0!s/'3!s/'6!s/'9!s/'=!s/'@Q31QIh!$j~-SI!&^E3SIjO4SIkeQIkQ72Q5hQ5hQBaQ1CO2SIlQ5[O2SImQImQ5hQ!s7$p-0f0!sM+p-0f1g03CXSIn!2W>%5kQ1=Q5[!,0q+!&[z$A!&[zb=Q!&[z5!&_24>!&_2+SIoQ!&\>:>!sG%p!sG&!&_8'!se$SIq!s>']!s>1rQ!&\_->!&\_Hf1O2!27+$f!25G$3]1si3^1kn200112A00012113]13^i3_1a!s?%3_!s?&2A12CpB013_SIsQ5k!wT%Q5k!wO%!&Ye$O4Q1^O4SIt!xw$m!sN7dQ!&oW$!sN$!z@%mQ!sW+!s8+!s`6jQ1T!s`+v!sN=vQ1lO4!,6H+SIw!s{@r!s{+x!sN=_!tK/y!t|'y!t#?6`!sW+z!sN<8:!t|4{!s{@d!s{+|!sN@]!sN+}!uL?!wS%ZO4SI~!uL'~!t|=H!t|3J0!xY?!vR,J1!sN&!s/+!t+6R!t+42!sS=X!sS43!tY?6g!tY+4!u_'uQ31QImO1SJ5O3SJ6O3SJ7O3SJ8O3SJ9O3SJ:O3SJ;O3SJ<O3SJ=O3SJ>O3SJ?O3SJ@O3SJAO3SJBO3SJCO3SJDO3SJEO3SJFO3SJGO3SJHO3SJIO3SJJg03D]SJK!#4]%!#3n+g!$MD%9>g03EhSJL!$D_&>O2SJ!&_a%QG!$Xt$>SJN!#GaH!#OG8?o!#OG@!$MS$!-FCR?qQ2PQH9!-F/>O:Q!#7SC<!#7Sb!&zW&!#7SA9!&o_E9!&o_69!&o_69!&o_39!&m$IJO!&_P$JP!1?w-O2SJQeQ!s&&SJRQ72!zw$sQIuQJIQ!y\'p!,Je+!yW'GBSJSQJMQ!y=a!,JiB!$63$!,JiVPQH^!,JiC!yBAJO!&[s$JT!0Zv-O2SJUeQ!s&&SJV!vT-tQJHQ!vf3GQ!sJ0vQJF!vx+!2}b%!/x8%!vx$H\SJW!vx/p!$e@'!#rzl!,[8A:wQ!-kE1JX!$K]_A?Q!&[~-!#f]F=PQ6k!#k=$!+GS%?!,xG$JY!#kKK!#K%$!#R&/!y8$!7T#%!8RN$2SJ!8>M$PQCZQ!&Z1$1TO2SJ[!#Y;'J[!#}&$1JQCZf!sZ$\!#l42!#Kx$!#Ry$!'OR'1PO2!&]F-41O4SJ]!zCQjO2SJ^!,b_-O2SJ_eQ!s&&SJ`!yw-wQJE!yw,!%Cy$!#4p'1eO2SJa!%D#$Jb!sE$K!sH$KQ3h!#h[&O2SJc!sR&dQJaO2!s@/eQ1m!#i5'3!s1+O1SJfg03J6SJg!#9R%JfO2SJ!$ang!#i@%!6`\C!#kF,!u&+!#o>1JiQ>;!v23j!0%:+1e!,mu$JkO1SJl!s<'!sV+JQ2YQ1e!v7%!-S2-!sp%m!&?n,JnQ>B!sG3oQ9d!#P2+Jm!#Xs$Jm!sE$!yk'SJpQ>F!sa3qQ2M!tn&2SJ!+}}$!s7$!sl%PQJm!&@,0JsQ>J!sl3tQJk!uL&Ja!&@3-JuQ>M!sT3v!sT-!3%v+!sZ,wQJa!sC'C!vx$!2Ex%JxQ!v\,a!vV,1f!vV&!sN'y!vP/z!vP$!sA'{!vJ1y!vJ&y!vJ2|!vJ$!s['}Q!v90y!v9&y!v92~!v9$!s[&K0!u],1f!v3/K1!v3$!sN'2!v,-y!0+;-K3Q1f!s='!v#$!|S'K4!v#,Jc!yW-d!v#%!sN+5!v#-K6Q>B!sA,7!v#0K5!v#%K5!v#1K8Q>F!s[,9!v#0!s[%PQK5!v#1K:Q>J!s[,;!uW-d!v#0<Q>M!sN,=!sN,K5QJc!sN,>QJd!s=&1!$|`Q!s%/!%BM2!/}Z4!%B_,!/}?+!%Bc$K?!sf4!1Fm,!s/&!/~]&!-=H+zO3!%bP$K@!st0A!st&!s/,?!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!#Ab$!#OB6!s$~!s$~!s$YSKB!#P]+!&vW3!+70%=!+70/4!s2-2!sU6:Zf>!sI-!s21!sI&Y!s=/SKCO!+8k4!sy0W!-F&-!sy9V!sy1D!1RA4!s+%PQ1Cf>O2SKE!tv<!0]S+SKF!#OjCS!#NnT!,#R$!&wF'SKG!#OeB;2!#O;A!23\'1!5NE$KHO1O2SKI!t82JO7O8SK!-?dD!s=9!0+pVEt!0+p2K!$faI!,:g%!%FG$\!0&\$KMQ5a!2Ir-!-Iq$Et!1AD$KIO3SK!-=e&O8SKO!uaZ!w[E!xRC4!01o'2Q!wV'!#TRHKP!w}0!u?%Q!u?[!$joO:\Q=O!v~853O3QKPO3SKR!v~-S!v~~!v~K1!+{u$2SKT!{P+UQ;9!tp%V!vW~!vQ&!vL54`O3QKTO3SKW!vL-X!tZD!-M^\h!2Q:08O2!$Ba$KYO3SKZQ4dQ!2W#'!z>BM!sS$h!#]8+K[!u/}!t~%KHO2SK\!-SJ$K]!t|TK\!t|-^!t|w!tc&!2NZH!w6%!tc0_!xj~!1^g$kQ:pO3SK`!s-&a!vdU!1dC,Kb!vdxa!vdU!tc/c!tc}K!vHJ]!tc4d!tcD!#3G?!2PP$!1V>'Ke!su`!y%&eQAN!#f`$K!#fR&SKf!t$`!#6s$:!/+7'Kg!suD!#8%X5`!-TB,Kh!'8D:BO6SKi!&pY-!t=V>{Q4!0o#-eO3SKj!xxH!s[%Kj!#?y$!sl+>{!}M0;5!#8\$5aO3O!#ld,KkO8!s$5SKl!s,%m!%q6~!s+$!+o^$N!s+$Oi3`5__x14pB013`!#lE%B!%VXT!s%/9d!-+U%Mf>!#_11nQJkQ!04['Ko!#aS&KQA[!#h&+!#`\'f4O2SKpf?O2SKq!#^K+r!#`G-!sD%sQ2Mf?!#_,%!,2z'SKuQ!t4,Jf>Q!05i,1ef5O2SKvf@O2SKw!%XT'!t'%<~f!+S:'SKx!sn+f@!sf,6O2SKyfAO2SK!7PA'!+qg&K!+T@&;E!2K,/;F!-/I&?L!s?0?M!-/b,AQG!ut${f@!sb/M!1X@$!sI$!8Ny%K|!2Jp0;P!sJ02Yf?!$Mw$K}O2SK~!2Jg&!+W6-B!u:$L0!s,%1!t31WO2QL!1^?$!&uL$BO2Q!03r-O!$<<$!sW%@!#op$L2!u<%!s3%!&ug'QL3!xW1!sN$!tQ%@!#o{-!s$%!vp%!s+YSL4!s515!sV>!#st0!+ryX!2JD,3`!#td$!s+$!04[2O!$#R%!6mY$2Mf!3Ax%L6Q;>f2f9f!4[p+!+49IP!+$6$Of3f:fAf7f8f>f?fEfFp!+rj=3Ep!5ih%!+r[$=p+06@OQSL7!#vM-pB!%]o~!%]oC!#wsC!/uM6O2SL8eQ!s&'!#wr+xQJD!#~k4s!#~k$Q!#~fl!#}ug!#}N%I!0/_$L9!#:?ML9!#~''!#}uc!#}d5rO2SL!0@z'QL!0Er$Q!#}Z@Q!#}=KJ^!/pz-O2SL;eQ!s&&SL<!x>-yQJCQ!$6[7!%%V$9>QJL!$/}d!/:=B!%#Q$!$6<S^Q2PQI1!$6<YJP!$$P1L=eQ!s&&SL>!vD1BQ!s80zQJA!{n46a!{n~!{ng!1Q$%`O2O3SL?!{vO?!{v~!t`$SL!2bI'QL@!{vt!/_n,O2SLAeQ!s&&SLB!xF-{QJ@!xF,JbQJeQ6c!$,3'JfQJgQJhQJiQJjQJnQJoQJpQJqQJsQJtQJuQJvQ!$#h4!3Gy&LC!#|g+!/kI'1eQ6b!&CW%!sN'D!#|g,LE!/k>%!sA%F!#|g/LD!#??$LD!#D\0LG!/k>%!s[%H!#|g/!s[%PQLD!#|g0LI!/k>%!s[%J!#|?+6b!#|g-LK!/k>%!sN%L!sN,LD!/k>-LMQ6b!s=&1CQK4QK6QK7QK8QK9QK:QK;QK<QK=Q!#}9j!#ke,!#hXD!#fSD!#d:D!#bC~!#bC0@_!#bC$!#b&-LN!sk+!#Ll~!#Ll6p!#LcmKnQKrQ!#K532:O2Q!#Jy,!#EZ~!#EZFQ!#C`~!#C`s!/f,7O2SLOeQ!s&'!#5P+|QJ?!#:p4e!#:p~!#:pld!#:p$!$BmNLP!#:p~6dO2SLQ!#:p+Q!#:ptd!#:p/ReQ!s&&SLS!xF-}QJ>!xF5^!xF~!xFn]!xF%T!xFOT!xF~!t`$SLU!xF,U!xFu]!xF0VeQ!s&&SLW!xF-~QJ=!#I08!%4F$@wQ!$X`'@wO!8|P%QI!+Ri$>!$RC~!%4/$!#IDR!$RC$IP!#ID\!/`S,O2SLXeQ!s&&SLY!vX1<Q!s8/J0QJ;!$K$1!'r}$eO2SLZ!#Y|%[Q!$J{/X!$Ja,L\!sR&]QLZ!$J{/L^Q2E!#Dn,g03KQSL_!#Ds%>;!t7-`!#DJ'!s;%!#DK&!sy$9=!sP-a!#DL-bQ>B!sB-c!#DM0a!#DM%a!#DM1dQ>F!s\-e!#DN0a!#DN%a!#DN1fQ>J!s\-g!#D#,Z!#DO/hQ>M!sO-i!sO-ap,1S!sP,jQLZ!s>%Q1!'tE&!s[%k!#GR+!'tE'1eQ2D!'dV%!sN'!'dV-L!'dV$!sA'n!v'1!'dV%Ll!v'2!'dV$!s['p!v&1!'dV%L!'dV1L!'dV$!s['r!uX,2D!v%0!'dV$!sN'!$Kq,Ll!'t:-LuQ2D!s=&!v#%!yl+v!v#,L\!y--]!v#%!sN+w!v#/xQ>B!sA,y!v#1w!v#&w!v#2zQ>F!s[,{!v#1w!v#&w!v#2|Q>J!s[,}!uW-]!v#0~Q>M!sN+M!$Ke,LwQL\!sN+M1QL]!s=&1!#J%~!#J%P!#I=a!#o?$K]!$0Z'!$0A-M2!#K,~!#K,MK!$-J+!#K,-M!3BtC!$+a~]!th&97Q!$+H-M4!#Lj+!#r_$M5!#Lq~!#Lq~!#Lq$!#r0,?=!#lW,!#qt,M6!#M=2<!#qL$!#M=,!#p}->Q!#pi,!#lA1M!'G_2!#Me~!#Me~!#Me~!#Me+H!#Me8M8eQ!s&'!#?9+1QJ:!$n-4@!#HE&S!#e&~!#e&/c!#e&Z!$n%\JT!#e/1M9eQ!s&&SM:!vD19Q!s802QJ8!#Bi+L[QL^QGZ!#_g-!#Ar'L`QLbQLcQLdQLeQLfQLgQLhQLiQ!#?;4!''7&!#_d+r!#<7+GY!#_d%!'+w%M;!&|=3!sc$!#<1-M;!#<1$M;!#<1/!&|=%!t:%!#<',!sU%PQM;Q!&|=5!sU%!#;U&GYQ!&|=3!sH1M;!&|=/Y!s:&1CQLvQLxQLyQLzQL{QL|QL}QL~QM0Q!#<F~!#<F]!#;B~!#;BSK!#;B3!sh+!#9S~!#9S~!#9S%!#9/66g!#9/0!#8_~!#8_~!#8_~!#8_=R!#8_9<eQ!s&'!#5/+3QJ7!#5/22J!#5/d!44=%!#MA,;!#MA,I!#MA%!44b%M=!#5/0!sc'!#5//=!#5/%=!#5/3!t:+!#5/-!,{z%M=!#5/3!sU+!#M/'I!#5/1!sH4M=!+2Y,Q2I!s:&!#5/~!#5/~!#5/~!#5/O!#mR5!#5/~!#5/~!#5/F2:O2SM>!#52~!#52~!#52~!#52IX!#529?eQ!s&'!#52+4QJ6!#Fk3!/RW$!#Fkjb!{OG?a!%01+!/`hUPQ1JQ?!+/T$!#F~a!/CV,O2SM@eQ!s&'!#bf+uQJ5QJVQB:!s8%O2SMA!/BgD!s$,g03LlSMB!tT&JOQ!%BG%tQJJO3SMCO3SMDeQMDQ4mQ4O!%B[$MEQMCO2Q1tQMEg03N2SMFQ1Ig03O9QDiQ31!%OX%Ba!u<$30QBa!4ml&!%/?$MGQ31QBaO1O!,9s&1!/-a'!9mF7!s5-6UO1SMHO1!s$;!sx7!;ma0!/->'!sm=!sk&2vQ!4y7'O3O3Q31g03P<O1O5SMI!uJ$!s%~!s%68]O1SMJ!u-;!s$USMKQ4nQ30Q2}!s/,33!s8E4nQ31Q2}!$qN+SML!s,%M!v^$?!xR$Q;c!xp$bO2SMN!s?6fO2SMO!s?6xO2SMP!s?6!13v'MQ!sD6uO2SMR!s?586O2SMS!s?6;O2SMT!s?/!t#8_O2SMU!sf69O2SMV!s?6EO2SMW!t#C8NO2SMX!sM=!s[8^!-5F$!s<&O1SMYO3!s$ASMZg03QASM[Q2sQBcQDj!%H4&0!%I3Y!5'Y-!%I3=:!z+$!%I3@:O!%I35!s_$!s;']!s;7Q!s8&!%I39O2SM\QIjO5O7Q!#5+$]dQM]g03RMSM^p,2fxQ1IQMIQMKQMMQMZ!v9&Ijp+06>!v;]:!v;7H4!uz>;!uz7;!uz7;!uz4;!uz<SM_Q7>!%L0$Q2s!57i%<Q2ug03SXSM`!|c$vO1SMaQ!#7Y+W!#7g'MG!s='j!sF-YO1SMb!s7-ZO1SMc!s7-[O1SMd!s7-\O1SMe!s7-]O1SMf!s7-^O1SMg!s7&8!tF'8^!sI'!4}L%!sW+7G!s4,_!s=-I!sK0J!s40K!s40L!s4,w!s/&B!sp+!u3-7P!sO+8W!s=-R!st0S!sK,P!st'!u3'B]!sO-W!s]0X!s40Y!s40ZO1!#;y+!s$ISMh!sA=iQ30g03TaSMjg03UgSMk!,;T&^Q8!/E[%MjQ!s=%!5/Z%3VmSMlQ8NQ8PO2SMm!sM0!5%K%g03X5Q2:QMlQ8E!/JU$2!sO2!5$1%qQ86!sG%!t=1!52k%qQ7f!sE5!53l'qQ7b!sE+1QMj!%i8/MnO3SMoQMJQ!,I+$!,Ko'!,K^'!,KM'!,K<'!,K''!,Jr'!,Ja'!,JP'!,J?'!,J-'DhQ!,J711WQB{!u+%!s=0!#T]%!sB8X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=85b!s=87E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9!zG97!z'97!z'97!z'&!,R::!s$cSMp!tA$pQ7o!s/'m!s/'l!s/'{!s/&8=!s/'I!s/'S!s/'Y!s/&E2!s/'5!s/'8!s/'<!s/'?Q31QDp!#3<0q!tk3Q!%wC'DpO2SMrQ!,HZ$!t=%7o!vM%!s=3m!s=6S!sT9S!sT9I!s=<oO4SMs!s@4=!sW9=!sW&t!s@3!5=[$!sW4!5??$4SMu!s@7!sW7l!sW&v!s@7!sW$1QMrO1SMw!v{3!w,-Mq!w0&ImQBaO2SMxQ5k!s4%QJ4!#:2+!s=/3!575+!sB42!sB>1Q8N!s=60!sY=I~Q8E!s=6}Q89!s=6|Q7_!s=6{!t/>zQ8;!s=6yQ86!s=6xQ7u!s=6w!t/>vQ7x!s=6uQ7f!s=6tQ7b!x&&x!#?[>SMy!s1&9SMzQBA!#VN%4mQ5hg03Y=SM{Q4O!/n:$2SM|Q5kQ!s9,Q!s[$O4SM}!#VT%|g03ZFSM~!#Hb+4n!#He%!#K~4M_O2SN0QIjO5SN1Q!/oL&8QM}O3dQ4og03[GSN2Q16f0O1Q16f1O!9EI$tQ16f2O1f1f!<PB&CQ6of3f2O2!s/%!1^c$N!#a?&!sI+!/=?$!s/$0O2!sc&6f3O1!sA$!$&P&N4QN!sB'4O1!t$$!sB&g03[e!5aU%3f0n20!&+|&12!s-%0i3a2b2pB013ai3b2b1!s2$bpB012CSN5Q!uM4N4pB113a!s+$bpB1!sO$6f0Q1<Q2tQ1yQ2sO1SN7!&5b&s!w>%!uM$!sK%!uO$Q1<QN7O2O3d!&KH%rSN8f6f5f4f3f2Q94QMEQMC!s+$!#\5&!%rp$?!%rpb;Q!#MN5!#Pc4<!#PcE<!#Mg6<!#Mg6<!#Mg3<!%rpIN9f0O3i3c1l!wg$cSN:f1QMF!{%6N1O7f0O6ONQ!5_T,g03\ISN;QN9g03]NSN<QMzO1SN=!zY$2LQ2|Q!&4_$!<D{$3^RSN>g03_ZQBcg03`bO2SN?QN=O2O2Q33O3SN@!xI$!5[w,!7oF%SNA!#i6,0!tP%aeSN!6D5%6=QN9QMzO4!5a>:!7q1%6!7q1$SNC!5aA,!/l>$!uA$biSND!uA&EO2O1g03ckSNFQN9!se$g03e2SNG!sJ&!6>k+O!$y<%!5]`$!vK/QN;!z#&@!z#c<!z#I=!z#F=!z#7=!z#7=!z#4=!z#KIQ!y#0!xN5!6]n%SNJ!xN2Q!xI+>QNI!xI@!6_T%6!6_T$SNK!xI5IQ!x<%QNFQN!s|'!x&9Q!5g{EA!t@&?!t@&L!5g~0!5gq7?Q26!5fE+Io!vf%2O!5gA2Ip!s@/!5fy-Ir!s@0!5fb,Iq!st0!5fS3>!$}J$!sG&SNMQ2<Q7!9l8G6C!wh%!we/O2SNN!{R,f0!{N3B!{Nc>!{NI?!{NF?!{N7?!{N7?!{N4?!{NKO!{NC!;\Q%SNP!{N<@QNO!{N@!;^1%6!;^1$SNQ!{N5O!{N/O!s|&!{N3!wq0C!wqc?!wqI@!wqF@!wq7@!wq7@!wq4@!wqKRQN=f1!wq51u!#Au$!ww&E!ww'S!ww<AQNR!ww@C!ww&A!ww&T!ww+1!ww'R!ww/R!s|&!ww1!#4?F!7s3%6!7s3$SNU!#4?EC!#4?/!x,BB!x,,SNV!tv$!#4j5!xA5B!sX%W!sX/!5t}7!8&?$NX!sO0!5tu6!sO&Y!tR0!#5H3B!#5H$!sG&SNZ!#5HM!7u~7SN[!#5H/!|O+E!|OcA!s@&NV!s/'W!s/'Y!s/'X!{R0B!{RK\QN=f3!{R86!{R-!;dP%SN]!{R<D!ud&F!udcB!s@'!z-AC!#35EC!#356C!#356C!#353C!vaK^!~@@!;h|%6!;h|$SN_!}-+4!~@'^!~@/^!sS%!~@4!we47!we-!9Hd%SN`!we<E!we&G!wecC!weID!weFD!we7D!we7D!we4D!weKa!we@!9M8%6!9M8$SNb!we+5!we'a!we/a!sS%!we0!#6}F!7ya%6!7ya$SNc!#6}EG!#6}NF!w6,!tq$!#6zGF!sU3!#6w7!t%$!sL0!#6t6!sL4!#6q4F!sG0SNd!#6qMKf1O2SNe!#6t4f!#6t/!|429!|4$NeO3SNg!|'<H!|'&J!|'cF!|'IG!|'FG!|'7G!|'7G!|'4G!|'Kh!|'@!;q~%6!;q~$SNi!zs+8!|''h!|'/h!sS%!|'2!w--I!w-&K!w-cG!w-IH!w-FH!w-7H!w-7H!w-4H!w-Kj!w-@!9Sa%6!9Sa$SNk!w-+9!w-'j!w-/j!sS%!w--!#41F!7}y%6!7}y$SNl!#41EK!#41NJ!w4,SNm!tr$!#44GJ!sX%n!sX/!#477!t/$SNo!sO0!#4:6!sO&p!tR0!#4=3J!#4=$!sG&SNq!#4=M!8$l7SNr!#D00!{^'K!{^&M!{^cI!s@&Nm!s/'n!s/'!&eb&No!za0J!zaKs!za@!;x\%6!;x\$SNt!yS+<!za&!uX%N!uXc!0PC&!z&BK!~8FK!~87K!~87K!~84K!vUKu!}O/!y1$L!}O1!vn9!9V8%6!9V8$SNv!vn+=Q1y!$4#$N!}K:M!}KOL!}K/!#3t$!}KHL!sX%y!sX/!}K8!t/$SNz!sO0!}K&g03f5SN{Q2:!}V0!sZ&|!sZ,!}X9L!}X%!s}&SN}!}X2SN~!&|Q+!w/-!vm3!z]+O!z]cK!s@&N!4w|&N!-\-&N|!s/'z!y`0L!y`JO0QMaO2O1S!yc%O0!xZ%Mo!ycD!6z&%6!6z&$SO2!ut+>Q!y[;N!y[OMO!#E3/L!yXHM!sU3!yU8!t%$!sL0!#7w&!yM5!sR2!yJ9M!su0S!tu%!yJ-!#7Y$!0lx$N~QN5Q!#sS'wQNw!#sK&v!#sK2w!#sK+wO!#sK/O!#8l&!=7&$2vQ!=C#%<!sm$dO3QNwO3SO5Q94Q1=QNwQ1=!x;;!<&W%6!<&W$SO6!x;+@f0!x:9P!x:=D3!wJ%N!wyHO!wy'N!wy?O!wM'!sL&SO7!w|?!sU/SO!/|<$O9!x&8O!s~-SO:O3SO;!x,2i3d1bpB013df1Q2wf0O6!vi;!87f%6!87f$SO<!vi+?!#A$;O!vj=;\!v;%M!vjHN!vj'M!vj?N!v;'M!{e<!55H%!{Y>N!si0SO=!vR2g03g=SO>Q;]QO9Q;]!vO;!9]A%6!9]A$SO?!vO+A!vO<Q!#3ONP!#:+,O@!w6$!vkHP!sX%A!sX/!vn8!t/$SOB!sO-SOCQ6|!#kB$!vY4!%n&&!z0%DO3SOE!#373013cf0!w^&O8O2SOFg03gYQO8O1SOG!zA2!}j/!vV0!|7%OF!tY%!{G%H!ws5i9SOI!#IFC!7,w%6!7,w$SOJ!#IFER!wsOQ!#8D0P!wpHQ!sU3!wm8Q!{]'P!{]3!#3@-!sL4!x-5Q!sG0SOK!#I:M!70^7SOL!#I:&fAQBC!xG1!{w;!yy$!u86!zM&Mp!{P/AQ!z#%N!tz6!#W_'AQ2yO2SOOQ2zO3SOP!u:01ufC!#a6,!9g75SOQO2SORf0QBCQOPQOQg03iSSOSQ1=QOO!#AN/S!#ANb!$]D$CQO@!s/'!#i'&OM!s/'B!#AN/P!#ANJTg03j1SOUQMi!v3$O2O1Q2zf=Q2yO1SOVQ4mQ1=Q2zO2SOWO6QOP!#<X%2z!vL$tQ1=f0!vh$!#91$QOWQ1ufB!sv$f0O6SOXi3e1!+W|$e!w2%f;f1g03k5f1Q32Q32Q4of0O5O2i3f2Hr!sq$f!yB$0SOY!&MH$i3g3Hms!sn$g!s+,2ri3h4__rc!s:$h!sb$gi3i4Hinv!s4$i!+G3$n211100001012!$5V%!t2$ri3j3Hf!tE%j!sSEk2HR!sR$k!sRC!{U&!sL&0!sL-122000i3l1e!u-$li3m5Hacc!uW%mi3n4Hac!uK%ni3o4Hsok!s4$oi3p3Hfb!s3$pi3q3Hv!s3%qi3r5Hpin!sk%ri3s4Hsc!+]H$si3t4Hsc!+@6$ti3u2Hz!u=$uf0O1Q3>Q71O!2,Z,!6^~+!1'a'!6]O'!$S@$rO3SOZO2SO!6Q{'!1+F'!6\_-{Q!sL%!1/`&!1,/+!1,A&!1/&+2!s^-o!s^&]!sC'!1-<'!1-N'!6Yw0!sU%^!sC'!1/7'A!s/'C!s/'!1/m'!10#'!6X&0!sp%!11s'!6Wg3!6WF-4n!6WF%8PO4SO`!$>X'3SOaO3SObO3SOcO3SOdO3SOeO3SOfO3SOgO3SOhO3SOiO3SOjO3SOkO3SOlO3SOmO3SOnO3SOoO3SOpO3SOqO3SO!w>$sO3SOtO3SOuO3SOvO3SOwO3SOxO3SOyQ!6SN:!2=~&9Q95Q9<Q9AQ!6Oh-9EQ9IQ9SQ9UQ9V!'Kb~!'Kb45Q:6Q:7Q:8!,>$P!s%D!&`+$!&mg8SO3!&mC&Oz!sP3!3mp'<1Q:L!sP-!54u&!s/,z!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!&mm~!&mm~!&mmp!&mj=KDf4QKCO4f2Q:[!/~R;5!&li+!&k`,!67/57!s~'E!24>2O!0F%~!0F%'!&j/V!%_c$AN!&i$$!&j:1O!5|sC!0GDE!02_e!0H0~!0H0~!0H0X!6%1[:}!0E\0!sdQ;1Q!5{a0!sd9!0Gl~8!zjA;5Q!2/F/O}O7SO~!t<+;<O8SP0O8!s$E!%CV~!%CV?!#E^R;S!08|+DCQ2NO3!&WO+P1Q2Pf?!08W$7!sL&1Jf6f9O2Q=1O!5z{&;H!&U1,!&Tf-?!5x_';K!s?0!3as$WO2SP2!sI+NfAO!&T~/!&;3%1JfD!0,%$!&Tq/L1!sG02Yf@!+'E%!&Te&!&UA-CfBO2SP3!s,%4!t&1WO2QP!8@W%MQ1!&VH%LQG!0ea&=Q1JfIfJ!sI$!5yQ2IO2!5y:$!s7'HO2fN!t-+E!uW%YfF!tm';U!sR$MQ!5yN$Q2PfDfE!s{0Q1JfCfDO2SP!'<O%P5!+6o2!s+~!s+4!%Hw~!,@e+!5y1[;[!#j?1Q!5xh2fKp!5xjr!,7?-!,bt~!,btP!<0l$!'r|%!5uA';feQ!5qS2Ox!5qSE;hQ;iQ!5p[<!#3d>!#D[$!#RD4=oQ<5O3SP6!#Qu&P7!sS3!4ii+l!#RG/P!5/G&!s/+!sY,!4AZ3!4jh+k!t@&9O3SP:!su-!2R7&!tP+!t/5!sA,!sJG;!sJE!u$,Q!'D75!tm%!to&!ss=;!ss3;zQ!5g2+P<!s`<!tL>;vQ;k!tL-SP!0F^&!sv>!sA,;!sJF<!uHE!tC,!snY!t^F!uz,!'HP3;|QP9!wH67!u/F!yZ~!yZ3!t^~!t^X!#]8+P!vg,<5!ya->!u#F!sJ>>!sJO;!sJE!u#5:QQP6!u#-?!sk=?!s/4!sJ~!sJ~!sJZ!#UR~!#UR~!#UR~!#UR%Cif2QCuO4SP@!#UH99Q<9!#U6,A=f9Q<=O4SPAO4O4SP!0FhC!#S@D!5klD!/y[E!%k0C!/y}E!%k0C!/zG~!/zGp!4<D[<[!2W8$PC!sgZ:yQ<`O7SP!5?fC!4<<D!5^6O!#RMF!#RKu!%n]U!#QS$K!%4-%!#R#1E!#Q,+1Q<j!2YT+A!=>i$2Q4qQAXQ?8!#Qq+!6Nf'1Jf3Q<r!0VG$!sQ&]!sc$[!2XG%!sY'D!0XF/<wO2!2XA%Q!45^'7!0Kl$!45F&;E!,vs$PFQ?NQ?OQ!44s$;W!0s8&G5!0s8&?Q!0s8&D2Q2Yf!+YP%PGO2Q!0s2$;XQ2P!#PD$O2SPHQ!6JS~!6JSo!&~o2!5YOJ!#O[%!2YM+X!s5&!#PI'!2YVF!5Y[VN!{J$!%nQ&!#Mz$=5eQ!5X:/O[QO!3hp01!#M=E:RQ:MO3SPI!#?n%J!#<h&!s/~!s/~!s/~!#?nh!#=^<!#=7%<!'X6'!/R3;A=!13T2!#=Zd!5VXD!5U/D!5SlD!5R2D!5PoD!5OQ~!5OQN!#f+,!3r8W!50n0@_O3SP!-]w'!5MT:!#;HrQ!#31=!#:h'=Vf9O2QAU!#9t'=T!2lx,!5LX-D@!s?'=\!0kK7:O2SPL!s,%M!10Q+QP!6_W45f;O2SP!5K/$PO!2lT/;AO2QPN!sZ46f<O2SP!/1l$PQ!5OP'eQPP!sS$<z!sj'!tw$G4O2SPRQ!/1[$Ac!12E$=O2SPSO2SPT!t+0;!1kp$PU!5Hm$PVQM>!tc-!5L?&P!+zO$O2SPW!#dqi!#;3U!,hr,!#cc-!2F]7!#:z1!#;H'!2mHUe!0aD0!yG'iQ!5Kr$2!xh$XO2Q!5Kd6O[!5Kd2Ov!#:rS=oQPI!#S_'Y!sE3;wQ:M!sE+!4r~&!s/,Y!s/4!sJ>Z!s/~!s/W!u&G!sJA!#;,w!#QU,!#:k7<=!#:fk!#KZC!5HDD!5GSD!5FbD!5EqD!5DV~!5DVN!#:f,!5CO8!#9j~!#9j;>1!5C4&=~!3#%$!#Lg&:!#MB/3gO2SP[!sI,!4]P$>!#MW,2PQPM!#MD&DA!#9a0PO!4\A/!#9N4PQ!1C7'I!#9;,!#9&$!#8n'PV!#8Q$!5C/%!#8F~!#8FE!#tz0!#8AG!#Ll,!#8Fh>6eQ!5BG2Ou!5BGH>8Q>9Q!5As,!-3pX!z#?!s%%!#5M$!#L|+!5=D$PO2!#f,&U!-QY/P\!sX:QO2SP]!s['!+5m&>UO3SP^!#9n&uQ!59^$!st+!53Z&!s/,\!s/4!sJ~!sJ~!sJh!w'+!vx+!vj+!#pO+wQ!/Z4$!vu-`!sfO!+;['kQ>!&6V,!sq&a!u7=!sA+`!u7W=oQ!5Di0Pb!sd'b!tB=!sJ~!sJ3!v[?!#tu4!6j@3!5=~+!5fz,!s/&q!5=u?Pc!tY'!wCa!sA,!snGc!sJ=!w_~!w_W!uNQ!v>>!#4+~!#4+~!#4+{!+92~!+92~!+92qPd!#]:8t!#sr%!3W2-!#I;&Cs!1i0'!#IV&8Q:!$hJ%O4SPe!#IPB!4:2D!/hTE!$Ik[;5!+/m$!$Ik1P!tcE!-euD!56nC!/j[E!-faN!sH:!/j}~!/j}p!#uQ[>u!1k?^<_!1k?G!3$^~x!zjA!3DA$!7Hk+PgO7SP!-Q}+!5/pDO8SP!3D9P!$IkX!$IYQ!-y8$!3Mx$!,{X&!#Lq$SPj!-R-/;!'xl'?4!#`r$k!&'J'P!&oC&DB!#w:2mQCvQCwQCxQCyQC{QC~Q2PQK{!#us'K|!#u~+Q!s1%!7BZ'4vQP!#Q&$fC!-mn&2LQ;T!#u{$LQ;UfKO2Q;VQ;WQPH!$G?0!'C_$PnO!$G@$n!$G@~!$G@3SPo!s;2!$GCf!$G11!5'MW!#Q6%!5'W0f9p!5'YrPSPp!#QO-!s+$!&ivH!#vh$?WeQ!5%n/O\QOtQ!5%i;2;!4Aj0!4xSI@f!&hQD@h!x/%!3C#7Pq!3B|-?jQPXO2Q!4{16O\!4{12OsQ!4v-1OrQ!4l~1Oq!3?o02QOpQ!4cj-O]QOo!#f+/!'U7T!4bOg!#pU+!4azS!4aa'@CQGCO2Q!4a48Q!4`v:!w:$!4`k6O]!4`k2OnQ!4Y_1Om!4Y_E@PQ@QQ!4Y3-!-hPL!#XjO!#D6,!#CEf!/`t,!#9y~!#9yZ!#9^32:O2Q!#9T-rQ!#6J~Q!#4Ta@ceQ!4T%2OlQ!4OR-O^QOk!4OR<!#4f2@iQ!#3Y0@k!{E&!#qo6^!4OG2OjQ!4Md1OiQ!4I>1OhQ!4I#1OgQ!4Ak1OfQ!4:L1OeQ!46l-O_QOd!46l7!uH+!46l+!uH2~!uH%!46a6O_!46a2OcQ!40n1Ob!40n2Oa!40nZA7QA8Q!4/q:!zy?!#Qx$!$Sa-!7>^+P!6>/&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#X]~!#X]L!#9z'!1Q+D!#UU9A@O6SP!#QpC!1QH~!1QH~!1QH~!1QHA!3{;]AgO7SP!$y:+!3{;~!3{;-!#6F>AS!#P@,v!1R6>!3xM$!$2L&;O2!3Qd~!3QdH!$1e:!3x/~!3x/,!1F:0!#?y$AeeQ!3vq/!%B{+Q!'xXc!~/F!#Xg,!~x:iO6!yyP!'w\,PvQAjQA!+RI+!x0@7Q!3u413>QAmO1!#?[3`O4eQ!3STXQ!3S=9OyO3O4SPweQPwQ!3S8$!3S$'O`Q!%Gy2!%H3'!%HE&!%HW+JQ!%I-2!3R/E!%J0+!3R/<!%K'+2!tU3!3R/4!%L8+!3R/3O[Q!3QiTSPx!3QW5PxO4SPyeQPyQ!3Ae'BkQCJQ!33S?!#K42!#<?$:FQ=p!$ki%!#<G&SPz!#k02~!$_l94QCiO4SP{!0tq0SP|!|6D!#NWC!0Qf[CVQEwO7SP}!sgZD6Q!#cI$!$3H+!33U$!#8F[!#O[=!$Yj&!6OE%!#aV/Q0!%&%%4O2SQ1!#a,+!sV$5O2!218$SQ2!2jd%P!2?I$SQ3O2SQ4!#`|&Kf4!$Ch$Q5!#`o?!#8,<!#_@+!4%j'7O2SQ6!1&`%!#7R%!1Vr&!$0{$5p!1VR/hO!02m/Q!31X0!3,L-!3&B7!3#5,!${yP!3#;$CgQ=oO3Q=p!#KJ&Q!$q,&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#KJ~!#KJ~!#KJ2!#yyE53!+md$!#yy0!#6XY<]Q!2~Y~!2~Y~!2~Y|!2}yP!w6Q`QH!3?%-!2~&8O!$n?~8!$n6M1f0!#;J2Q2Lf:Q2Mf4!2~]&?9Q?<Q?@Q?BQ?FQ?JQG!$Ff&;f9!3w[%!/dK$fEQ2Pf;!2bn$Q2Mf<!2}Sf!#;xH!$ksGf0QQ6!2}nX!#<`1f5!2}zQ!#=$$!3w[0!2~#6CpQ!2}l~!2}l[!yg@!s%'!#7X$!#ba+uQ!8wP+Q!%&k&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#>=~!#>=U!#NX-!s+/:Uf<!,JF,!2}K'V!s=/!%^Y$!8nl<<!s\'Y!s\2!8nb4!$^+J!%^Gf!%]Ng!2}l~!2}l~!2}lq!$8mF!8]zD!8\kD!$`dq!2|pD!%[K~!%[K,!'wo];=Q;>Q!%['$>f4!$aD+E!2^\$PQ<xf=!$a]-I!2|:+!s?0;D!2{~+!8VP/C}!%[_+!2{g%!sY'J!s@'K{!8Un0;!,2,'P2!,1X&!#W0$@!$8h%=!6=n'U!$8|&?Q!7b]$PQ1J!,/y%PGO2Q<|Q2LQ=0Q2P!8Sa$O2Q=!%Y8~!%Y80!$%CfN!#C;-!s+$P!%X~+!2{lY!#CG%!2{v'!2{Z2fLp!2{\h!-jv-!/t:~!/t:R!#ZlC!#<_$:FQ=q!#c%1!%,DB!%qe2<9!9&}0!$OT-<!%rC;<?!s\3!$r$f!2{u}D?!2{Z1!sdP<\QO}!sd-D!#6Ft!#OyEPE!#c<$!#cN$9!$4i+3f6O2Q1Jf!3Nb$3!#P$%!$p>%1Jf8!$p;%!%gA'f<Q2Pf6!3OK%2MQD9Q!2b`G!#39N!#O0/!2|\'D:!#N^1Q!2|=-f5!2|?1!#NK$!5OA0!2|DG!#9^>!|M+<5!#L`%:!#FB&!s/\!#Fx8!}EK!3\j,<A!|Zg!2|+~!2|+h!2z&F!%KYD!%K:f!8&$[>y!~v1!#BV:!#BJo!#B20B012li3v4__p!sv$3v!{lKPEQ!8$Y'B0!%K:+!4Un%!s@&<l!s@'?:!1AV&!#A#$8O2!#q-+<sO2!${}$LQG5!#BO$!%sw&7O2!#Ak$!s7'>O2fC!3[>%LfFQPS!t0%!$SF$;f<O2SQ;!$|?~!$|??!#@\/!s+$lpB113v!#4y%!2{CD!#570!#]0+!%In'5p!2{TN!#5[$H!#5[-!$&n2!#5>@!$qP%1!#rB-!%hV&!s/]!#5IA!%[og!4e3~!4e3~!4e3o]!4e3$Q!%H@C!%Y4D!#P4,!2{~8!#igy!zgA!%1{$>0QAUO2SQ>Q<oQG!7Mj&4Q=[O!4bu%Q?QG_QG1Q!1Mv$AQG3O2SQ@Q2PQDFQG4O2QPTQ2MQQ;Q!2|Be!#3IZ!#iB%f0!2VTG!#35W!2|QBE!#Aj57QCCQ!2yM-!2u]<Q!#3^L;|!$KF,Q!-0k&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#~z~!#~zw!$K&~!$K&~!$K&~!$K&b!$JA,!2uL~!2uL+!#5?>!$J3@2LQ=c!#|6$!$s%$!2uG~!2uG@!$J&T!2u>i!%CI/p!2u>;DM!#F/V;wQ=q!#9O'B!#31&!s/\!#TRM!#TG&!%/$6!%{O$!$Bfe!#F[~!#F[~!#F[W!#F<D!%&Gf!%%S,!2u_:!#F`~!#F`;Q0Q!#FU'!#FC-Q@!%P#+!$0U$i!$0U~!$0UL!#F9I!$0C9!#F9^!#3`%!5Oh0!2us=!2nY%Q!2jb%!2g[&Q!2dp?OZ!2a|$QCO4SQD!sP$!2dL$!2d$$!2c\$|QEFO2SQEO2SQ!s0$GO2SQHO2Q!2Vz$QDQQHQBCQ:DQE^QHPQ!2R,&HcQ!2QW-OZ!0SP5QC!/8d<QCO3SQI!/8d'QI!0SP4QD!2QW&QGQBCQEfQ!2Q9,!zP3!$Q3,!$PT~!$PT+!$P5D!$On,!2QY$O!$OntQ0QQ1QQ2Q!$Nt+JQQ5Q!2Q~7!|II!$Nr59O2!$No0:!{p%9!$No$7p!2Rb'p+05j!$No1EiO4QEkeQEleQ!2NQ0QF!xH$oQEp!1jZ~!1jZ\!#5O5!%-s3!#<G,D5!4dQ-!2M]C5!3gY%O4SQJ!zsC!2KSD!{=E!%>h<D!2Ku_!3fP]D?QP!1V44O8O8SQK!#:l_!$&~H!#ep'!5_C%!1mO,PEQ!3bP$7!$%&%?!#gT$Lf;Q2P!3q5$!#fZ-5Q!1W>7!s++SQL!#:YK!$#[2!}B+PO2SQM!0sR7!}Q$!';r&Q1ff3f!<W\$p+04ap+06AO=!}Q-!#~T~!#~TR!2MEv!19s~!19s~!19sf!%fv_!-u$4vO3SQNQ!7wm$!#Ky%O!#KC&!s/\!#Ky8SQP!%6iM!#H=:!2=IGbO7O8SQ!$xHC!%SsD!%RzE!2=k~!2=k~!2=kn>y!2=k~!2=k/!#MC,!2='2O8SQR!s1,SO!%Oi~!%Oi_f<!%Oa'QTQPlQPmQ?@!#ZJ%2PQ;B!%N[$PF!s4$F!s4%D!#yq%2Pf@!%N`'PQ1Jf>f<O2QK}O2QKsQ2LQ2O!$?&$?!sK/!2<7]QU!sA=V!s;2!$<Qf!#F++!1^#\!#<$$!1^11fop!2<$YKSQ!#;|$!%@K-!0~6~!0~6~!0~6~!0~6\G<eQG=eQ!26f0QEQBCQG@Q!26H~!26H^!#JlE!#I~D!25X,!#GG~!#GG62:!#GG0!#FN]!#FAG6bf5!#FA~!#FAp!1Xd~!1Xd~!1Xd~!1XdiQ1C!s%B!#DbO!#CwD!%TM,!#>]~!#>]ZQTQPrQ!#<?~Q!#:b~!#:b~!#:b~!#:bpEeQGFeQ!24d1FQBCQGIQ!24F~!24F[!z[3!#^J9~!#^85P{!#s^F!23CD!#N#DE!$cZC!#ep,!#\]+!#epq!#;}'3!#\F9Q9f6O!#f7/f4!#\/A!~A@!$P`,M!24h'!#<>02DfF!#<>$!#<9%!#f#-!#<9~!#<9R!24~~!24~~!24~~!24~iQ1!#9SB!#[T:QNQ!2qi-QX!#Zh&!s/\!$GJB!#=_e!23tD!&-Tg!&,hN!#Vy+!#??~!#??[!%lf-9!&#F$!%lf+Q!%~z$!%/j$!#UB<!#U?~!#U?x!24LV!0AM/!s+$!#AX~!#AX~!#AX~!#AX]UeQGVeQ!22j,!1Rv'GeQGiQ!1O=-GlQ!1Ml6Go!0CW%!1H3$Q!1D=$!0@;~!0@;U!#B6I!$dO+!#yZ-D4O4SQY!#6&BH!$|5CO!'[eZEwQO}O7SQ!&9a+H!#e2%[!#B7[!v12H:QPmQ2Lf6Q!%Pu$!A4f$P!4h|$SQ]!%=D$P[!#Aw2SQ^!#AtF!#vb-SO2SQ_!#At%T!#At$SQ!1CI/f!sB$DO8SQ!0LQ-!0Cd~!0CdlHAeQHBeQ!1A86HEQHHQ!1=7-!1;k6HPQ!17?'!16q+!13~~!13~[!|jC!|HF[!|He!|%/\!|%%a!|%l_QPmQ!{w%!{n'=!$1w3SQb!{nJ!{a7p,1S!{\0!z<%!{\~!{\ueeQHfeQ!10z6HiQHlQ!1-4-!1+h6HsQ!1$6'!1#h%!0|u~!0|u[!{Ye!0Rc,!#7ilI2Q!#72HQ!#6R~!#6RyI5eQI6eQ!0y]6I9QI<Q!0uh-!0tD6I@QIBQ!0nm$!0nG%!0jf~!0jf[!ytfO!ytwQ!yt~!yt~!ytIReQISeQ!0g}6IVQIXQ!0elBIZQ!0cb'!0c<+!0`I~!0`I[!#4mpa!#4mn!#<1GQ!#;c~!#;cyIceQIdeQ!0_3BQ!0_&3!0^w-QC!s8'!0^w?!0]~0SQdO4SQeeQQ!-6i-!0X>3!s86!0X1&!0We'!0WF'!0W#4!0V`'!0V<'!0Uu'!0UV'!0U74!0Tk'!0TL-J5O3SQfO3SQgO3SQhO3SQiO3SQjO3SQkO3SQlO3SQmO3SQnO3SQoO3SQpO3SQqO3SQrO3SQsO3SQtO3SQuO3SQv!0HD2Qu!0HD0tQQt!sJ4s!0Hh2QrQ!0B%1Qq!/:}2!0A2,!/:}XJxQJzQJ{QJ|QJ}QJ~QK0QK1QK2Q!0981!/8NW!}-0!s%D!#c72!&vO6!05`0Qw!s[3!9?U5u!$@T2:J!06V%!sq0!6j'&!s/,w!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!$~H~!$~HL!s$~!s$HSQy!#dM7!s+/:U!%SP-!06SCKEf?!sI-!s21!sx&W!s=/O!06PAZ!9;m/!sv/!+I0'Y!sv1!06M=?O2!tm<!%i{+SQz!$RPY!05uE9Q!050%Q!'GSC!/M[f!0/[}KUQKi!uA%!#`IC!0,dD!&-e\:`!/yu$!&-eP!0,=D!0'aD!0&FD!0$gD!0#LD!/~1D!/}\D!/||D!/|O[Kh!wkAA!9:{$!0$R+!t6+!/z48O8SQ}!s,%~!#}w~!#}w,!+IG/i3w5__x1!t'$3w!sA$!+IVZ!/z6'@Q!/xm,R0!/-q0A!/tJ0Kpf@O2SR!-'Q+R!-nh&<~QL6!sn,3!-f}/?!'#o'KvfAO2SR4!$#Y'!se%D1f!&sB'SR5!//T+A!s\$yfBO2SR6O!-,I0<s!&1N1!%S~$K{!+J{,!+JX-P2!/wo&K|!+Jq0Q!s?+~f!5Pl-L!tf$!$XH%E!+K2$!+Jb/P4!sG0<}!+JO+!sG%!'cS$DfCO2SR7fCO2!sx1WO2QR!%b''1!+LJ$!'%S1L3Q!9,~$!su$?S!/y$13!+L8'AO!/y$o!wV'8!s519!sV>!$+;f!+J,33w!#Yq$!s+$8f0Q!/xh`!#of%!/xr<fMp!/xtTRSR!$zx/pB!-mf~!-mfE!/x>:QpQ!/s81Qo!/or0yQQn!/p+2QmQ!/jv1Ql!/jvsLCQLEQLFQLGQLHQLIQLJQLKQLLQ!/hGfQ1!#5vN!#EY,!#BUD!#Aj~!#Aj+!/gC,!#9y~!#9y<p!#9pgR0QR2Q!#8s32:O2Q!#8i,!#3o~!#3oFQ!~/~!~/X!/fe9QkQ!/aW1QjQ!/\I1QiQ!/Y%1Qh!/Y%2Qg!//53!/X7-!//5VLkQLmQLnQLoQLpQLqQLrQLsQLtQ!/R|1!/+|WQ!z5P!~/r!/+|f!/NED!#L0D!/ML,Q!'Ek/!~w~!~w}!#EV-<u!#@x,!#EL+!#3@2=!#E5$!#3@-!#Dp,?Q!#Df,!#@Y0!#3e~!#3e~!#3ex!/Le:QfQ!/IY25QM:Q!/%QHQ!/%D7QvO3SR;O3SR<eQR<Q4mQMEQR;!/%<&!-I^3LQ3!-wb,!-{9/!-{-0!-z{0!-xB1!-z`/!-zU0!-zJ>!-z?0!-z40!-z%>MXQ!-y7>SR=!-T+/M\QQdO5O7Q!v9%>dQR>Q!-vL4LQR=!sY&Qdp+06>Q!-t:;QM`Q!-t,K!-s}'!-su'!-sm'!-se'!-s]'!-sU5N!sA'mQ!-p8=R?QMnQMJQ!-c&4OZQ!-c&F!-b10Q3!-`_3OZ!-Yu%rQ!-`e7!sF/!-`T6!sF/!-`C6!sF/!-`26!sF$!-`&6QMqQMyO9SR@QPx!|$&4mQ!-Za3!sF$O4SRA!-Za&Q!-Z\2!xu$!yV/N0!yV$SRBQ!-ZQ+RA!-ZQ$Q!-Vg5R;Q!-S[7!t$$RB!-S[6QN;QN9QN<QR@O1SRC!-SQ7QN>QN?QR!&B7$3!xd$DQ!-R~3Q!-Ry0R@!,ho1!-R_7QND!tJ&!,pD+!-RU$QNG!s@&!Br1+!#Rd&!-RP8NIQ!u80RDQ!-OKB!ts5!-O17R!-O13!tc:!,|f;!-No2NM!,U;&!-LF:NO!uD5!-IAA!uD5!-I#7R!-I#3!uD4!tR'RQRC!-F9,RDQ!-EtB!tR5!-EZ7R!-EZ3!tR2!vh=!-E@1NZ!vh+!-Af3N\QRC!-?u,RDQ!-?X?N^!u66!-<P7R!-<P3!u64!t@+!-<3>Na!t@6!-9'7R!-9'3!t@0!vN=!-8i1Nd!vN+!-5@3RDQ!-5+?Nh!t|6!-1|7R!-1|3!t|2!-1|/Nj!s~6!--t7R!--t3!s~-!uz=!--Z1Nq!uz+!-'$;Ns!tb6!-$u4Nu!tb/!,~/%!tb0!sf/!,y~-NwQN}!sL&SRG!,zWD!,xV1n!t29O!,x<1!sL+!xF%!,u?$RGQO4Q!,t/=!,sm1O;!sk+!,px<!,p^2O=!tn'!,n%:!,dn2OE!t5/cf0QOFQ!,jmCOH!t6+!,jD9!,j&2OK!sX+!,f\MON!s\+!,du-Q!,dp1OTQOUQR?!,bz-QOVQ!,bh&OXpB213eQ!,aY&!s5$!,aR/!s2$!,aJ%p!,aBGp!,a;Gp!,a5g!tl$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$!u>%!,`d$ti3x3Hn!,`I$xf0O1n10213d12001021113l1112!$hm$!$@g$!B`wF6!?m_%6!?m_;61p+060p+05!?m_G6!?m_Aei3y3Z!3Y8%yi3z3Z!#T<$3zi3{3Z!$l6%{i3|3C!4Sx%|i3}3C!s@&}i3~3C!sg&~i403MZ!vh$40i412T!sY$41i423_H9pB0142i434HGRm!s4$3i443_H8!s3$4!wp7!x>/i453_H7!sS$5!sSE63_H6!sS$6!sSE73_H5!sS$7!sSC!sF+0!ss;83_H!~Y$48!sSE93_H3!sS$9!sSE:3_H!x-$4:!sSE;3_H1!sS$;!uwE<3_H!s3$4<!sSE=2_H!sR$=!sR?!~`%014<i4>4HRZ'!s4$>!u0C!t$110!t$9i4?4Wlb!}L$4?i4@4L22!w<%@i4A4L21!xl%A!#3-Bi4B4L20!zD%B!sTEC4L2!s4%4C!sTED4L19!wz%D!sTEE4L18!u<%E!sTEF4L17!u\%F!sTEG4L16!u\%G!sTEH4L16!u\%H!y$EI4L12!sT%I!sTEJ4L1!<Eo$4J!tXEK4L10!v2%K!sTEL3L9!v1%L!sS?!yY%M5HSPL!s5$4M!s[$5i4N3Hol!s3$Ni4O3Hao!s3$O!zvCi4P4Eout!sT$P!sTEQ3Ein!sS$Q!vQER2Lh!sR$R!sRES2Lp!sR$S!sRET2Lw!sR$T!sRC!sL$6!uMC!sL$7!sLH8!sLH9!sLH:!u4H;!sLH!#5WC!t`H!#4oEU3A5!#;j$Ui4V3A!#<R$4Vi4W3A!4iL$4Wi4X3A0!s@%Xi4Y3A0!s@%Yi4Z3A01!s3$Z!u|%i4[3SST!s3$[!xkE\3SPB!sS$\!v^~!v^4!v>1!tm=]3SSS!sS$]!sSE^3RTC!sS$^!sS?!w@%_4B47p!vX$_i4`4B47z!s4$`i4a4B47S!s4$a!sv$9i4b3AS!#3[$b!xkCi4c3AS!#?2$c!zzR0!wB~!wB&i4d3AS!#>U$d!woe!vm%e3HFK!vP$ei4f3HHI!s3$fi4g3Hfl!s3$gi4h3HKF!s3$hi4i3HIN!t/$ii4j4HOU!zu%j!w#Ek5Hstr!#Dq$k!ugEl3H!{L&l!sSEm3HHD!sS$m!sSEn3HPV!sS$n!sSEo2HW!sR$o!sREp2H!{_%p!sREq3Hs!#8=$q!wpC!sL$!#<8$5i4r2MF!s2$r!xvH6!sLH7!sLH8!sLC!xsC!sl$!#8iR!yg<s2Zs!sR$s!sxH!#5]~!#5]/!wz+9i4t2MP!s2$t!y%Eu2M!yU%u!tRH!#<'~!#<'3!ulE!u:%v3Hsc!sS$v!sS'!#CN<w3HS!#M[$wi4x3HR!#;V$x!xiEy2H!~z%y!t4+!#=F;z4Hto!#Ce$zi4{4Hpo!#6G${i4|4Hpo!s|$4|i4}3Hav!s3$}i4~3Hpd!s3$~i504HlenpB0150i513P19!s3$1i523P!$%8$52i532P!s?%3i543P!$%W$54i553P22!s3$5i563P!$$i$56i573P18!s3$7i583P!#H^$58i592P!sY%9i5:3C4!sL%:i5;4C40f!s4$;i5<4HSPL!s4$<i5=3HA!~~$5=i5>3HDI!s3$>i5?3!u9'?i5@1X!s1$@i5A2M!tA%Ai5B2m!v:$5Bi5C4reg!|o$5Co").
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

Lemma top_cellC : forall F m M, agree_out F m M -> (forall x, in_franges F x -> ~ (SP <= x < sp)) ->
  forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v.
Proof. pose proof HATOP as HATOP_keep; clear HATOP_keep.
  intros F m M Hag HFx a w v Ha0 Ha1 Hc. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  apply (cell_agree_out s6a_segs F m M a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. apply (HFx x Hin). lia.
Qed.

Lemma frame_cellsC : forall m M (regs0 : bvmap 5 word),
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

(** * COMMENT's inline flush_pending, the instance of DeflIfpA.ifp_stmtA at +0x1c28 -> +0x1d4c (zlib 1.4):
    s7 = &strm->state, s2 = the shadow base, s11 = &strm->next_out at entry, and the stage's frame-cell fact FC
    (holding COMMENT's spills at SP + 40 / 48); a3 = strm and FC again at the join.  The walk parks nothing: s5
    (&strm->adler), s11, s2, s7 and s0 pass through untouched (they are outside COM_CLOB); s4 = s, s1 = &s->pending,
    s10 its shadow byte, s6 = &s->pending_out, s3 its shadow byte, s9 = len are the walk's own (in COM_CLOB). *)
Variable FC : (word -> option byte) -> Prop.
Hypothesis HFCk : forall m M,
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v) -> FC m -> FC M.
Hypothesis HFCc : forall m, FC m ->
  cell s6a_segs m (SP + 40) 8 ((strm + 40) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 48) 8 (strm + 40).

Definition COM_PRE (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  getr regs 23 = zw (strm + 56) /\ getr regs 18 = zw 2147450880 /\ getr regs 27 = zw (strm + 24) /\ FC m.
Definition COM_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 25; 26; 28; 29; 30; 31]%bv.
Definition COM_OUT (regs R : bvmap 5 word) (M : word -> option byte) : Prop :=
  getr R 13 = zw strm /\ FC M.

Theorem ifp_comA : DeflIfpA.ifp_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB
  ((waddr! (AddrA.f_deflate + 0x1c28)) : word) ((waddr! (AddrA.f_deflate + 0x1d4c)) : word) COM_PRE COM_CLOB COM_OUT.
Proof.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL HHP P2 (P23 & P18 & P27 & HFC)
         (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs. pose proof HK96 as HK96'.
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK, HKF, HK96'.
  (* s = strm->state, to the _tr_flush_bits call *)
  destruct (DflA6a_X.fcaA ROM mem S p zp ds flush ra sp RNG K HA HF regs m1 m Y HDI HAF P23 P2)
    as (R1 & Hms1 & A10 & A20 & A1 & Hfr1).
  (* _tr_flush_bits *)
  destruct (call_bits6aF ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF TFBITS R1 m1 m Y
              ((waddr! (AddrA.f_deflate + 0x1c34)) : word) SP
              HDI HAF ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) ltac:(unfold FB_FRAME6a, DEFL_FR6a; lia) A10 A1
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact P2))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hfr2 & Hag2).
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
  assert (T2 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M2 a w v).
  { apply (top_cellC _ _ _ Hag2). unfold Fbits6a, FB_FRAME6a, ds6_SIZE, DEFL_FR6a in *.
    intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia. }
  destruct (frame_cellsC m M2 regs0 T2 HFR HSPL) as (HFR2 & HSPL2).
  pose proof (HFCk m M2 T2 HFC) as HFC2.
  set (X1 := tr_flush_bits Y) in *.
  pose proof (FlushPendF6a.fp_len_equa X1 ltac:(lia) ltac:(lia)) as (_ & Gfl1 & Gfl2).
  (* the return, to the __asan_memcpy call or the join *)
  destruct (DflA6a_X.fccA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 X1 HDI2 HAF2 HSPL2
              ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20)
              ltac:(rewrite (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); exact P18)
              ltac:(rewrite (Hfr2 27%bv eq_refl), (Hfr1 27%bv eq_refl); exact P27)
              ltac:(rewrite (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact P2)
              ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & B9 & B26 & B13 & Bnz & Hfr3).
  pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                _ _ _ _ _ HHP HDI HDI2) as HHP2.
  assert (K20 : getr R3 20 = zw S) by (rewrite (Hfr3 20%bv eq_refl), (Hfr2 20%bv eq_refl); exact A20).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold DflA6a_X.fcc_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - (* nothing to copy *)
    exists R3, M2, m1. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [apply agree_out_refl|]. split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HFR2|].
    split; [exact HSPL2|]. split; [exact HHP2|].
    split; [unfold COM_CLOB; reg_frame|].
    unfold COM_OUT. split; [exact B13 | exact HFC2].
  - apply Z.eqb_neq in Efl.
    destruct (Bnz Efl) as (B10 & B11 & B12 & B25 & B22 & B19 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    (* __asan_memcpy(next_out, pending_out, len) *)
    destruct (call_amc6aF ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF AMEMCPY R3 m1 M2 X1 n
                ((waddr! (AddrA.f_deflate + 0x1cac)) : word) SP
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
      apply (top_cellC _ _ _ Hag4); [intros x [Hx|[]]; cbn in Hx; unfold AM_STK in Hx; lia | lia | lia |].
      subst M3o. apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia]. }
    destruct (frame_cellsC M2 M3' regs0 T3 HFR2 HSPL2) as (HFR3' & HSPL3').
    pose proof (HFCk M2 M3' T3 HFC2) as HFC3.
    destruct (HFCc M3' HFC3) as (C40f & C48).
    (* the copy's tail *)
    destruct (fcdA R4 M3o M3' X1 (Z.of_nat n) HDI3' HAF3' HSPL3' C40f C48 C2
                ltac:(rewrite (Hfr4 20%bv eq_refl); exact K20)
                ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl);
                      exact P18)
                ltac:(rewrite (Hfr4 27%bv eq_refl), (Hfr3 27%bv eq_refl), (Hfr2 27%bv eq_refl), (Hfr1 27%bv eq_refl);
                      exact P27)
                ltac:(rewrite (Hfr4 22%bv eq_refl); exact B22) ltac:(rewrite (Hfr4 25%bv eq_refl); exact B25)
                ltac:(rewrite (Hfr4 9%bv eq_refl); exact B9) ltac:(rewrite (Hfr4 26%bv eq_refl); exact B26)
                ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & E13 & Hfr5).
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
    assert (EQT : forall x, fc_tower M3' X1 (Z.of_nat n) x = TC (TU M3') x).
    { intros x. unfold fc_tower, TC, TU. cbv zeta. fold olen.
      destruct (_ =? 0).
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_local.
        apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia. }
    pose proof (FlushPendF6a.DI_ext6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 _ _ _ HDu EQT) as HDI5.
    assert (AGT : agree_out [(strm, 112); (S, 5968)] M3' (fc_tower M3' X1 (Z.of_nat n))).
    { unfold fc_tower. cbv zeta. destruct (_ =? 0);
        repeat (apply agree_out_wbytes;
                [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn;
                    first [ apply sub_franges_here; lia | apply sub_franges_later; apply sub_franges_here; lia ] ]);
        apply agree_out_refl. }
    assert (HAF5 : AF (fc_tower M3' X1 (Z.of_nat n))).
    { pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).
      unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in AS1, AS6.
      apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ M3' _ HAF3' AGT).
      - intros x [Hx|[Hx|[]]]; unfold SHB, HIGHMEM_LO; lia.
      - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. cbn [in_franges].
        destruct Hx as [Hx|[Hx|[]]]; [do 6 right; left | right; left]; unfold ds6_SIZE, zsl_SIZE; lia. }
    assert (T5 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp ->
                 cell s6a_segs M3' a w v -> cell s6a_segs (fc_tower M3' X1 (Z.of_nat n)) a w v).
    { apply (top_cellC _ _ _ AGT). intros x [Hx|[Hx|[]]]; cbn in Hx; lia. }
    destruct (frame_cellsC _ _ regs0 T5 HFR3' HSPL3') as (HFR5 & HSPL5).
    pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                  _ _ _ _ _ HHP HDI HDI5) as HHP5.
    exists R5, (fc_tower M3' X1 (Z.of_nat n)), m1. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [apply agree_out_refl|]. split; [exact HDI5|]. split; [exact HAF5|]. split; [exact HFR5|].
    split; [exact HSPL5|]. split; [exact HHP5|].
    split; [unfold COM_CLOB; reg_frame|].
    unfold COM_OUT. split; [exact E13 | exact (HFCk M3' _ T5 HFC3)].
Qed.

End Walk.
End FXG.
