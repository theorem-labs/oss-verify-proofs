(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 c943554f1ee1e885b79de103e016ce5d *)
(*                    (ASan deflate() header stages, footprint form;           item 2a): EXTRA's inline flush_pending as one piece, the first instance of the shared statement DeflIfpA.ifp_stmtA r1: DflA6a_T's fxaA, _tr_flush_bits (DeflKitF6a.call_bits6aF), fxcA, __asan_memcpy (call_amc6aF) and __asan_memcpy's return to the join +0x1468 (fxdA), against the model's flush_pending (FlushPendF6a's call_fpA on the inline code, at deflate()'s SP). Kit: DflA6a_1's (                 ). r2 (unit-d       ): a frame-cell predicate FC, kept over [SP + 40, sp), rides in EXT_PRE / EXT_OUT. *)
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
Ltac2 kr_t_DflA6a_U () := KReplay.lz_vm "#%,EC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF!szi!ty+4SPLDC9!sxT2E16MemRel4cell!tbg6Segs6a8s6a_segsC56Stdlib6ZArith6BinInt1Z3add!sC=sub!||>Z!|2/!{B23nat!sEC1!vJY8DSLayout6p_strm!|n25Logic2eq00C8!|fUPropExec4getrK!~<D1K!tL74True01C!se@4BvWf!uyY:SymEx2Expr2zw!x-=div!sC=pow!vY83and00!s^<2lt!y&@1!s`>eC!#5@q:ds_pending!t%s<cs_avail_out!t's7ds!zz$!s~s>!v-,!u,$!xk<mul!tJwlit_bufsize!wVwtota!wV%!|EX7BitsLib2BR!#;;qFd!swrRZ!v^s9ds_window!{3wprev!s~whead!v$x_!zbxds_hash!t'$!#:69x00I!z|U4LibA5ExecF7mstepsF!#:~amkst!#?Qm7s6a_romC>!sye8DflA6a_U3FXG4Walk8fx_tower!#Gs;4bool00!~wY9!#<>$Tac6reg_in!#@G;4lis!#@g>!sF%1K!tuA2!#4n`6BR!#5[\!#Au';dsl_scalars!sqb:dsl_arrays!|af9TreeM!s0$tree_len!toc9dsl_pendA!#Hn_9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#>q'bufC!#DA7notK!#Q}B2!v2`5cell!xUc8p!#;%l6ZIface7arr_len!sxrget!#Lldprev!slehea!zI[Z!#3Q&z!#3Qc!sq'9zsl_inpu!#:;g<DeflBlkApi6a:zsl_outA!#UNh!#C4+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_fact!yfc6zp!#Lx?6of_natC!#54;length!#Qoscs_out_!}x]!uW'5zp_in!tns8cs!}<m!xH,5dsh_K!szq9dsh_flush!#aXq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twwfr!s|r!}<&s_amem!u{k8amem_rng!{\V3D6S3DS68ds6!#A/^!|H'8z!#Aw%I!#`R<0I4!#3?%9micromega:ZM!s1';!#3T$!tJ$!#lX=!#J4$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_soundK!#k<:!#RZB1!t:A=!t:0!sR6!{z&4f!ze5!tS&or!|yB3!sD@!vpF5!#s>gRtCellsA9rt_c!s0$!#6dcShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!#;M14rwin!#@@p8apart_ij!{E6;ZifyClasses;rew_iff_rev!#TF2Peano2lt!siB5mkrel!#7u;3nat!#rJ44Znat5Nat2Z6inj_lt!#4ZH5!#=#X:FillWinMem5!v8$!ub,5Lists7ListDef3nth!#:8<prod!#a7W3D6S@!#M<,_free:zr_!#A7%K!tAA1!#Uql3arr!u7_Slow6_1!u7$6wf_lbs!zxr!#]P$_i!#MF;3fst!wJk3ZRF!t7=snd!#|O@;bv_unsigne!#qUg4DS6a<ds6a!#yj'!s|k@!s|/_o!#N5h!t$6buf!#G[a=zsl!#{^,!ssa<zsl_next!srf!tg$!#xo+!#UF:8eqb_spec!#3O;7reflect!$%:=3eqb!#q3U7CatExec6wbytes!$:S:?!s<26BvBase=Z_to_le_!sc$K!#5z96Forall02I!vmX6!#op$8sidecond!#p`Z!sn+c_deno!xKZ!#qN+3mkE!~i=app!t/c6NoVa!#hOZ!sm,2F!#t1c3F0'K!x'i5!snY!$2},4e!#L=$!t^i3!sn`6!#<~$01!uLj3!snj!t^k:!w+j1K!$G4?5Instr;branch_!sXZ2!{Lc=symex_read_le!#s|78eq_ind_r!#ETH!$9/<6modulo!sF<9mod_small!#GtA9and_morph!sOB6eq_if!#vK88!#IH$f!t;C6mkapp2!sLB3in!#Je68ZifyInst7Inj_Z_Z!#JFDapp!#J#=9is_nonneg!sp69SatDivModCZ_div!sP&!sW'!w>;>pow_pos!sNC:pow!sJ&K!#V;?!#_u/2!yMD5Psatz!#\x7!sO82!tLN!#VDE4!$16^3rdnC!#3~b2ed!#}mC1!#@5Rbytes_le_to_Z!#KEg!#W/$Sym<sh_!#SB$sub!t%q6sh0_r!$L:<7div_mo!sG==mod!{3$boun!sMBneg!sM25!}l%PreOmega1Z;div_0_r_ext!sL>mod!sL'!{+K5!sOK7!sOK4!{R>3Pol!$Y#>1Z!#f@G7!#`y75False00!#G3B1!#FC_9scs!#FDh=!t^%_of_rev!#dq73and!t~[!t7,7pins_okI!#@$h0!#3pdvv!uJc8vb_go!#Hre8f!soj7rg!so$I!#FTf!#N#`7flat_ok!sk`6sok_ok!#8?J>Riscv!sE+8store!tR\!vu,>!#DI$!su'!~X3!#d$%e!#c>Ee!#A+A7!#e7%!#Dh<to_na!~Vd8!y?&!z0W!$I0,6acc_in!ska<rng_acc_litZ!$H<x3FRz!t$|s!t$|f!t$y4FRzd!t%|s!$<jY7!z[%F7accs!}k\!sl'8run_accs!#Qy_3cfg01!#6L_5aview!$O-d;entry!$og$!v9a<symexF!#{|%!uR_9sym!$qI%!vCa6s!uT$00K!slg!#XMj4!snj<I!w'j!#=$`3run!$v7=N00!#n|@5bv_eq!#>S`regs!#>Sd_reg!#Abdchang!$QkZ!sn-sr_pi!$U#Z!#3+&sr_id!v5ainv!vyc4s_pc!sh`9mem!#Ka^!v-+_logC!}6c6szwrap!#^476!#`[$!#Tcf<FlushPendF6a>!#ow&_sx32a!$3]9x!#Mid:!$`h$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_T. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflIfpA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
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
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FXD" g; fail end.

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

(** * __asan_memcpy's return (+0x13c0): next_out, pending_out, total_out, avail_out, pending (and pending_out again
    when the buffer empties, with s8 = S + 40 back from the frame), to the join +0x1468 (FlushPendF6a's fp_dA).
    zlib 1.4 (                  , a14.dis +0x13bc .. +0x1458): the return is +0x13bc, the join +0x145c; len is s4,
    s1 = &s->pending, s5 = s, s3 = &s->pending_out, s8 = &strm->next_out, s10 = &strm->avail_out; &strm->total_out
    comes from SP + 40; nothing is reloaded at the end; the same six stores in the same order *)
Definition fx_tower (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

Lemma fxdA : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> SPLD S p flush sp M0 -> cell s6a_segs M0 (SP + 40) 8 (strm + 40) ->
  getr regs 2 = zw SP -> getr regs 21 = zw S -> getr regs 18 = zw 2147450880 ->
  getr regs 24 = zw (strm + 24) -> getr regs 19 = zw (S + 32) -> getr regs 20 = zw len ->
  getr regs 9 = zw (S + 40) -> getr regs 25 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 22 = zw ((S + 32) / 2 ^ 3 + 2147450880) -> getr regs 26 = zw (strm + 32) ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x13bc)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate + 0x145c)) : word) (fx_tower M0 X len) s6a_rom)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DflA6a_U ()) [] "#DCkp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007=S1Ef3f2f1O<g008TS1F!sY>Q1Ef3O8g009hS1G!sP,5flush!sN$f4O5g00;:S1Hg00<<S1If5g00=PS1Jg00=mS1K!sQ$g00>JS1L!vI11!s+$!vt$MO1S1NO1!uu%O!s,%PO2S1QQ!s],!sL$RO1S1SO1S1TO2S1Ug00>hS1VQ!s%7g00?GS1W!sw%XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^Q!u+$?fS1_p,1pO1Q!t1%`!u^$@lS1a!wy%AFS1bf8g00BGS1cQ15!ts'!xl&dg00BjS1eg00CFS1f!sI$dO2dO3O2g00CiS1gQ1QO1S1hO3Q!t$$Q1bf9Q!sv,NO1S1iQ1eQ!sg&i!sg&Q1gp,1SO1!s`/:Q!tX01Q!zB%jO1S1kO1S1l!sp-l!sp,Q!w]3!s%D1!s%O!v0&mO1S1nO1S1oO1S1p!xY%!s$MS1q!s,%rO1S1s!uo/;!uo1!tr+!tH&tO1S1uO1S1vO1S1w!u|-w!u|/JQ!xe,wO2S1xO1S1y!t8/<!t8-1Q!vy%zO1S1{!s{-{!s{0p,1S!sV$!~`$|O2S1}O1S1~!s~/=!s~-RO1S20!sv,20!sv,f9!xa1>!s^-jO1S21!s^-1!tV6TO2S22O1S23!sn/?!uN1uO1S24O1S25!sv-5!sv0g00DmS26Q22g00EJS27Q1d!sh'!wA%28O2S29O2S2:Q1rO2S2;O1S2<!tJ/@!zu4!tH$=O1S2>O1S2?!tR-?!ww126Q1}Q!t0%@!t0&AO1S2B!t0/A!t04tO1S2CO1S2DO1S2E!t0-E!y%;|O2S2FO1S2GO3g00EgS2Hg00FBS2Ig00F^S2Jf>O2S2Kg00G<S2Lf>g00GXS2Mf?O1O2O2Q2IQ2Mf@O1Q!vO,oO1S2NO2S2OO2Q2HQ2Lf@g00I3S2Pg00JPS2QfA!vr%R!sk&R!sg'!tg$S!t'%LQ2Jg00KhS2TfBO1!s:%1JQ2TfCO1fBO2g00MGS2Ug00MdS2Vp,2dsO1!tW$7O1S2WO2S2X!tW'!sw%OCS2YQ2QfD!tS%Z!tS&Z!u<-!xI$[O2S2\O2O2fCQ!#:?KQ1EfGfFfEO<Q!vs$P`S2]Q1I!#4J61!s+1!s//1Q24!#3;/2^!s,%_O!#3U22`!t&:1Q!sT7a!tX=!s/$!t7%!s^5bg00Qa!uq>O6S2c!v?1Q2XfGfFO;!v&%S2S2d!vgNHfGg00TCS2efFO1g00U]S2f!s2&W5S2gfFO1Q2QfFO1O?Q2H!|:$Cg00XMS2h!sD%h!y/&O3!sG/YgS2i!sG%i!sG,!sD$Q2V!s?%!yi'O3O2O2!z0$[DS2jQ1>Q1>!uK%[^S2kQ1Ip,3RNGg00\fS2lp,2fxfK!}f$<!#:691!s/4!s%+z!w:%m!wG/n!w\7oQ1eO3S2pfIg00]gS2qO5Q!tN'0!tN=!y}+!s}8r!s}&sg00_:S2tfIfHfGO3Q2qO5O4Q16Q15O1S2uQ1ag00`YS2vg00a9S2wf0g00b@S2xQ2u!#4a,MO1!s~$Q!s?22=!s?&g00b`S2yQ2u!w;$3S2z!w<$c@S2{O3S2|!#5c+2f1O2S2}Q1bfMf1O2O3!#E=$i201rpB1120O2i211RpB0121O2f0Q!}C%2`Q2aQ2bQ!zp7IfH!zp$Q!zkPKfJQ2efIO1Q2f!s,%g!s,%QfI!z\0Q2h!s?%!zW6Q2i!sB%!zR7I!zR7!twTLfKQ2efJ!tw%!s,$g!s,%QfJ!tw4J!tw>J!tw;J!tw5Q!|D-Q!|?-!zj+OQ2pfMQ!z~22sQ2tfMfLfK!z;,2uQ!xw+!xn%Q!xn/!xi'!xd/!v?ONfMQ2efL!v?%!s,$g!s,%QfL!v?4M!v?>M!v?;M!v?5g00c`!zZDOfNf5!#9R&deS2~!sY/fO!sR'fNO8!sK%f0S30Q1I!sB%fNO4!s>%g:S31fNO1!s5%hQS32!sM'p!sM,iZS33!tY+fO!uX$g00jaS34!sz%g00keS35!us%34fOg00lmS36!#?X%2XO3!#K5$n:S37!u}$A!sw&0O1g00nSS38Q1@O1S39O3O1S3:Q!sP'!xL$1Q!s?%!~A'21x!xV$!{j$!s$,!yt$!v21P!v2+O!v2$Q!v,%!s=$fO!u^$Q31fO!v$$Q!u{%P!sV&!sC%!uv-P!u[+!sf$Q!ul-PQ!ug3Q!u;/R!u;4!u65!|3DTQ2pfR!|39RfQ!tm%!|3;V!|3C!vV1R!vV+Q!vV/S!vV$R!vV+R!vV/!sV%R!vV5S!vE+S!vV3S!vVAU!vVH!tl'T!tl$S!tl+S!tl/T!tl$S!tl5T!t[+T!tl3T!tlAV!tlD!xBDXQ2pfV!xB9VfU!tk%!xB;Z!xBB!v4%V!v4$U!v4+V!v4/W!v4$V!v45W!u{+W!v43W!v4AY!v4F!tW$W!tW/X!tW$W!tW5X!tF+X!tW3X!tWAZ!tWB!wcD\Q2pfZ!wc9ZfY!ti%!wc;^!wcC1fY!uw/[!uw$Z!uw5[!uf+[!uw3[!uwA]!uwD!tK'\!tK$[!tK5\!t:+\!tK3\!tKA^!tK@!wBD`Q2pf^!wB9^f]!tg%!wB;b!wBC!uk$^!uk$]!uk5_!uZ+_!uk3_!ukAa!ukB!t61`!s}+`!t63`!t6Ab!t6>!vyDdQ2pfb!vy9bfa!te%!vy;f!vyC!uV-b!uE+c!uV3c!uVAe!uV@!sh$d!sy3d!syAf!sy<!vODhQ2pff!vO9ffefd!vO?j!vOC4ff!uA3g!uAAi!uA>!sf$h!sfAj!sf:!v#DlQ2pfj!v#9jfifh!v#?n!v#Ej!u-Am!u-:fN!#IZPmflQ2efkO1Q2f!s,%g!s,%Qfk!#IZ%g00o5S3;Q1Ifmg0108S3<!tj&1LQ13O1Q1VQ1WO1g011@S3=Q1CQ2eflO1O2g012RS3>!s:/O7!we$!sy+3dS3?!sy'dQ1XQ!sj&f!sV%Q!se&f!se94jS3@!se7g!se1g!se-g0160S3A!sj$!#aL'!vE&1SQ2Q!sS$6!sQ%7;S3B!sQ$!sH$!sD'!#J;$18DS3C!sA23!sA%9`S3!#^sNnfm!sh'<g01;5S3E!sL$!vZ&!uz&!uB&!sQ'5O!#?:/!zzBqQ2pfo!zz9ofnfm!zz?s!zzC!w\$oQ!y9;!wa'efn!wa/!s5&!xH/pQ!y&;o!y&1o!s`6!x}:!s`0g!s`0!xx$p!xx9o!xx&Q!xs%p!xX+o!xs&Q3C!s<2!#4o$!xiOqf!sc+<Q!xd-o!xd%!s,$!u%$!sL'!xd2!ut'q!vV<p!vV1p!vV3q!vV<!s`0g!s`0!vV$q!vV9p!vV1q!v@+p!vV-!s<1!vVUrfq!sc'!vV0p!vV%!s,$!u%$!sL'5!|:NuQ2pfs!|:9sfrfq!|:?w!|:Hs!wv<r!wv1r!wv3t!wv<s!wv1s!wv3t!wv9s!wv1t!w`+s!wv-!s<1!wvUuft!sc'!wv0s!wv%!s,$!u%$!sL'5!{L7u!ur<t!ur1t!ur3u!ur9t!ur1u!u\+t!ur-!s<1!urUvfu!sc'!ur0t!ur%!s,$!u%$!sL'5!zhLyQ2pfw!zh9wfvfu!zh?{!zhHw!w:<v!w:1v!w:3x!w:9w!w:1x!v|+w!w:-!s<1!w:Uyfx!sc'!w:0w!w:%!s,$g!s,%!sL%5!z+0!u6$y!u69x!u61y!tx+x!u6-!s<1!u6Uzfy!sc'!u60x!u6%!s,$g!s,%!sL%5!yHJ}Q2pf{!yH9{fzfy!yH>p+01@!yKC!vY${!vY9z!vY1|!vC+{!vY-!s<1!vYU}f|!sc'!vY0{!vY%!s,$g!s,%!sL%5!xg-!tf$}!tP+|!tf-!s<1!tfU~f}!sc'!tf0|!tf%!s,$g!s,%!sL%5!x?Gp+01BQ2p!wb$!xE8!w|%~f}!xHBD!xHCBQ1I!ss$!v#+~!v=,p+01A!s?'!sL$!vCW!uD$!sq$!sl-!vL/!s:&Q2f!s0+g!s0+!sX+5!x>+!tf$B!tf/A!tf[!sq%!sl-!tf3A!tf+A!tf+A!tf+A!tf%!x>GF!x>&D!x><D!t_,!xDBH!xDC!sl$D!v@/C!v@[Fp+01E!sl&D!v@6D!v@+D!v@+D!v@+D!v@'!tHUG!vU&!sn$E!tH6E!tH+E!tH+E!tH+EO1O5!w`GJ!w`&H!w`<H!t],!w`BL!w`C!uzRI!tg&!uH$G!uz$2Hg01<GS3!w`$IO1Q2H!s{&!s6+Q33g01=^S3G!t2A!t$&HO1O8!v&$!sj%!#ZS%!s3$Q!$Co%p,1KO2S3H!s/$!#Wo2p+01K!#a`@!x'1I!x'+I!x'+I!x'+I!x'KN!x'&L!x'<L!ti$!uS$!x'BP!x'?!s<%f0Q!w>%K!w>2L!w>'Q!w9JK!w9'!se&!w9-LQ!w'>N!#eeB!tb,M!tbSL!tb'N!se%!tb-M!tb?O!#ca>!xe1M!xe+M!xe+M!xe+M!xeKR!xe&P!xe<P!tg$!uC$!xeBT!xeG!vt,O!vtSO!vt'!s4$P!vt/P!vt?R!#gWB!tPLP!tP'R!tU$!tP/Q!tP?S!#ek<!xD1Q!xD+Q!xD+Q!xD+Q!xDKV!xD&T!xD<T!te$!uA$!xDBX!~'I!vbLR!vb'!tQ%!vb/T!vb?V!#iOAp+01U!sg?W!#iP:!wI1U!wI+U!wI+U!wI+U!wIKZ!wI&X!wI<X!tc$!uQ$!wIB\!wII!uy$W!uy?Z!uyIX!uy+X!uy+X!uy+XO1O5g01?0!#<qB!$XW'ra!#<~/,2HHO<!v[$HQ2Lp,!#;`%O2S3I!s7$2sp!$G],pO1S3JO2S3KO2O2S3L!sb+Q2Jp,1SO2S3M!$I>$p,!$P\%!$AH4!s+'2=O1S3NO1S3O!$@133PO2S3QQ3KO2S3RO2S3S!t='IQ2J!#fF'O!$JW&!#fW'2UQ1d!$7Z,2S3TO2Q!u+'U!u+/!#]y'!sm,!#^2&!s[0V!s[1@!s[3@!tJ1i!tJ-W!sm-X!sm1!#pX%O2S3Y!sp'!#pl,2S3Z!uw&[O2S3\!sd0!#Qt&O2S3]!sd&!$Ok+!w@2mO1S3!$Ip%S3_O1S3`O2S3a!t-&bO2S3c!t-/g01@KS3d!y`$!t4%e!tr'!s;'Q1Jg01AQS3fg01B1S3gQ1Cg01BQS3hQ2Q!u}'!se$iO1S3jQ2P!s?/S3kO2S3lO2S3m!t[&nO2S3o!tX/ClS3p!tX+Q2I!tU$!s8'!#[5$g01E1S3q!t+1rO2S3sO2S3t!wL+uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|!#4~%LQ3|!#3nF_!#3n%]!#3n;]p+01\p+01[!#3nAa!#HCB!tc%HQ3SQ3{!tlGc!tl&a!tl<ap+01`!u@$!tlBe!tlC!tc%HQ3UQ3z!tlGg!tl&e!tl<ep+01d!u@$!tlBi!tlC!tc%HQ3VQ3y!tlGk!tl&i!tl<ip+01h!u@$!tlBm!tlC!tc%HQ3XQ3x!tlGo!tl&m!tl<mp+01l!u@$!tlA21!tlC!tc%HQ3\Q3w!tlF23!tl%21!tl;21p+020!u@$!tlB5!tlC!tc%HQ3cQ3v!tlG7!tl&5!tl<5p+024!u@$!tlB9!tlC!tc%HQ3oQ3u!tlG;!tl&9!tl<9p+028!u@$!tlB=!tlCoQ3ug01FJ!#?2e!#:;$E!#;b%Ep,1KO2O2g01G^!t,j!sO'O2S3}Q2L!s6'Q1L!$ek$3~O2S40!tD$I6!tD^A!tD'g01JLQ3H!uM$!#AP21Q3NO1S41O1S42O2S43O2S44!tN$K_!tNcI!ve+g01M5!uEdg01NQS45!#Ez&2S46Q2HQ45p,1Sg01ObS47O2S48!s=%!#B:+3TO2S49!s='!#Ab-S4:!s='!#AD&3WO2S4;!s='!#@i/4<!s=&!#@B&g01PfS4=O2S4>!sV$!#?M'3lO2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4!z/$HQ46Q4E!|nGD!|n&B!|n<Bp+02Ap+02@!|nBF!|nB!tc&HQ48Q4D!tlGH!tl&F!tl<Fp+02E!u@$!tlBJ!tlC!tc%HQ49Q4C!tlGL!tl&J!tl<Jp+02I!u@$!tlBN!tlC!tc%HQ4:Q4B!tlGP!tl&N!tl<Np+02M!u@$!tlBR!tlC!tc%HQ4;Q4A!tlGT!tl&R!tl<Rp+02Q!u@$!tlB!$UHB!tc&HQ4<Q4@!tlGX!tl&V!tl<Vp+02U!u@$!tlB!$QrB!tc&HQ4>Q4?!tlG\!tl&Z!tl<Zp+02Y!u@$!tlB!$N{B!tc%1eg01QnS4Fp-0p-0Q1CQ2yg01RJS4GO1g01S6S4HQ!s3'VS4IQ1Cf1O2S4Jg01T4S4KQ1C!sE$TRS4Lg01U6S4M!s;'UaS4Ng01V@S4OQ4Og01V`S4Pg01W@S4QQ!sQ&Q4NQ!sG$Q!sB%dS4R!sB:XHS4S!sB7f3O6S4Tg01XlS4U!se:YPS4V!#Mi$Z;S4W!s1&^S4XQ1CQ13O2S4Yg01[AS4ZQ1CQ3PO2S4[O3S4\g01[dS4]Q!sA%1rO2S4^O4g01\KS4_O7O7Q!u19Q!u+:4O6S4`Q!u#9Q!tz$Q4\Q4]g01\kS4a!s7$!tM%dO2S4bQ10Q41O1O3S4cO4Q4_O7S4d!tZ$38Q4OO1Q4dO8g01]N!t4,!uM$eg01^0f0f2g01^bS4fQ2vg01_<S4gO2S4hQ1a!s9&\f0f2O2Q4gO3dg01`H!yI$Jf1O3O4S4ii234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zX$6i274__p!s4%7i284__p!zt%8!z_+g01`gS4jQ2Hf1!#Ta$f0!wh&k!wU$O2Q2Hf2Q2LQ4kQ!#@;$l!s=%!sT$1!sT&m!sB$!|1-6!s+$7!s+$8f0!sU$!%0b~11!sk:;!#[u14!$u=5!s$QS4o!#]Y$Q3Mp,1SfGO4i297__arith!wT$9i2:;liafast_de!wx%:Q2LQ3Q!vI$Q1eQ!#310!~w$Q!#3#%Q4JQ!~k&Q4L!{29!~M8!|=<T!{zBW!s+$Y!{r&3`O2S4pO3S4qQ4]Q4^!{p&!}G>!}+C!so%!|a,r!|a1rO8Q4eQ4i!{V%!{J%!{A%!{9%!{1%!{%2Q!z|4!u0$s!z|4s!z|&t!z|1!sT$u!z|F4o!#_-,Q3]!s4+f4O!tu%9!xS-a!xS8!xV5g01aAS4v!u@$IQ1Cf2O2S4wf!s@$_S4x!vm$O4S4y!y#r`!y#Ig01b=S4z!s4$!#7{$!%=j%2S4{!yE&2WO2S4|O3O3S4}!yGK!#7h85O6S4~!tkB}!yb150!yb050!ybCi2;4__x!#5g$;!yp9!ys+!yE'0Q2Uf1!uc$O2S51!yz-3Q2LQ51!xd$!yw02Uf2!sX&!y{9;!z%8!#fo+Q3Y!$xo+!s>+f9O5!z34Z!t0%+02[Q!%FHBp+02_!$xh%1b`S5!s^$`O!$xS$1d7S53Q1I!s;$p,1SQ47O4Q2HQ!s=,!#OR/!sB4?!sB>!#O\,!sB4!#Oa,!sB3!#i&'4=!sB%!|a&L!#Og+f1O2S54!wE&!%+G$55Q3mO2S56!#m#$!|q$57g01eDS58!t,&ef4f3O4!wf%S59!wo+000i2<4len'!wk$<i2=2P!s2%=!vL%fPS5:!tu,!#p'$Q1EO2S5;!s6$!w:$O2S5<O!$Y$%g`S5=!w:,!uB-p!uB0>!yp$5Q3tO2S5?Q!th1!t`%!tZ/i<S5@!wf53!vj$@!w'5!s?1!#SO-3!#pN&sO2S5A!sK&a!#jl-s!#G=&O2!s$;!#H|Fd!#H|%b!#H|;b!tI$!vM%!#H|@!$hbB!{O%b!w;%!ys+c!{J9c!{J>c!{J>c!{J>c!{J>c!{J;54Q56Q57Q!zn+h!zn1B!y+>Q!z[+cQ5;Q!zB&Q!z=%c!z=/5>Q5?Q!ssB@!v853!s?0!yt9c!yt3!yi+d!yiT!vQ-d!x$9d!x$>d!x$>d!x$>d!x$>d!x$Mi!x$1C!x$Hd!x$5d!x$6C!x$Ed!x$;d!x$;d!x$<e!x$P!~iGh!~i&f!~i<f!tG$!uw%!~iA!$p|B!x'+f!yZ9g!yZ>g!yZ>g!yZ>g!yZ>g!yZMl!yZ1D!yZHg!yZ5g!yZ6D!yZEg!yZ;g!yZ;g!yZ<h!yZR!vO-h!wg>h!wg>h!wg>h!wg>h!wgMm!wg1E!wgHh!wg5h!wg6E!wgEh!wg;h!wg;h!wg<i!wgN!~AGl!~A&j!~A<j!tE$!uu%!~AAn!~AKj!yA>k!yA>k!yA>k!yA>k!yAL30!yA1F!yAHk!yA5k!yA6F!yAEk!yA;k!yA;k!yA<l!yAP!vM-l!wI>l!wI>l!wI>l!wIM1!wI1G!wIHl!wI5l!wI6G!wIEl!wI;l!wI;l!wI<m!wIL!}bF30!}b&n!}b<n!tC$!us%!}b@32!}bKn!x{>o!x{>o!x{>o!x{M4!x{1H!x{Ho!x{5o!x{6H!x{Eo!x{;o!x{;o!x{;30!x{N!vK,30!w'=30!w'=30!w'M5!w'1I!w'G30!w'430!w'6I!w'D30!w':!uU2!s?1!w':1!w'J!|~G4!|~%32!|~;32!tA$!uq%!|~A6!|~J32!x]>3!x]>3!x]M8!x]1J!x]H3!x]53!x]6J!x]E3!x];3!x];3!x]<4!x]L!vI-4!ve>4!veM9!ve1K!veH4!ve54!ve6K!veE4!ve;4!ve;4!ve<5!veH!|BG8!|B&6!|B<6!t?$!uo%!|BA:!|BK6!x?>7!x?M<!x?1L!x?H7!x?57!x?6L!x?E7!x?;7!x?;7!x?<8!x?J!vG-8!vGM=!vG1M!vGH8!vG58!vG6M!vGE8!vG;8!vG;8!vG<9!vGF!{^G<!{^&:!{^<:!t=$!um%!{^A>!{^K:!wyM@!wy1N!wyH;!wy5;!wy6N!wyE;!wy;;!wy;;!wy<<!wyFg01jPS5O!$Ak]HQ1W!%Cl'1eQ4Fg01kgS5Pg01lRS5Q!sG-O!&#U$J!%DM&O2S5Rg01ljS5Sg01mOS5T!vQ$QQ3fQ2Ig01mnS5UQ1WQ2JQ4fQ1CQ2JO2S5V!tD,!%EB%!sD%!t%-WO<!$$34!#z<$!#z7+!#wZ?Z!t>,Xg01nPS5!$#U&!t6-Z!#wz%!#wf:Q5Rf0!#uQ$O4i2>7!$&D%!s9$>!vT%Q5PQ5Q!uJ,VQ1^O1S5[!vR%!uZ'2!t?$\Q5SQ!vH1Q5U!v/45WQ5[Q2!v8'!sb%]!v3c5ZQ!u{+!sy%^!uvD\!uv,!uk%O@g01o7S5_g020>S5`g020ZS5a!|C%O2S5bQ1Wg021:!$eS$1S!z:'!zZ-O6S5cg022MS5d!|~&2JQ2JO4S5eO4S5fQ5`Q5b!v;+5cQ!s?%gO2Q!{af[!x-1WQ1[!{M+3~O2S5h!wt:!{9$5VQ1[Q3~!wj&!sX%i!wjdX!wj,!sy%j!wjDh!wj3!uO1[Q!zJ'3~!xf&k!uO:!uF$5i!z;&!z0fjQ5YQ!y}Fk!u93S5lO@Q5_Q!xu,[!xp,m!xpi\!xp4\!#5?/tO1S5nO2S5o!xxC\Q5n!xx&!sX%p!xxo!sy%q!veDo!xxA\!xx+5n!xx&r!uO:!uF$5p!xxmq!xxJr!xx5s!xx3\!xx,t!xxf!#6{&[!#7w8!#7o1!}L%u!#7oK!|c'!#7dh!~mFu!xs4!|Z+gQ!|Ih!u['\!vO9\!vO1!z{%v!vOM!z:&!vOj!|DEv!vO5s!vO,!yxg[!vJ4[!vE+3~!v@&w!#7;A!v6lj!v6Jw!v6=m!v6$p+03?!&DTOp+03Cp+03Bp+03!$be&!&:;C!s],!&:ATp+03D!sg$!%#g$3BO!%#g%!s0%g!s0+Q!s0&!&5A0!sE+!&5D8!sE+!&5G5!sB+!&:\4!#N0DG!#N0%E!#N0;!uQ-!#N0AI!#N0A!wHI!t>%!wHYGp+03F!wH&!%CY'3!%CY'3!%CY'3E!wH7E!wHAE!wH>EO!&>~ep+03H!u?$!u:&F!u:+F!u:+F!u:+F!u:7F!u:AF!u:>!&Hf5!yZGK!yZ&I!yZ<I!uO,!yZBM!yZC!vlRJ!tg&!vl$H!vl+H!vl+H!vl+H!vl'3;!#Th%!%/>,1!%no9!t,$O!%nr-!s8+!%ek,!ss&!%fP8!si4f!si>!%_Q8!si4g!si3A!si+!#X;&!vR&1S!uu&I!%Yr/!sR$!sI$!sE-4!sE$C!sB8!z#$!%KYQ3K!ta%!sl,!%NU13!%IP'3!%IP'3!%IP'!sX$!%oV3!{r/J!{rAJ!{r>J!{rYO!{r&M!{r<Mp+03L!ut$!{rB!&HG?!s<%f0!y4,L!zlIK!zl4K!z%6M!zl?L!zl4L!si9!zl=L!zl4L!zl6M!zl<L!zl4M!zP/L!zl1!sB4!zlXN!ta%!sl,!zl3L!zl+L!zl+L!zl+LO!%wD:!t'$!w7?M!w74M!w76N!w7?M!w74M!w76N!w7<M!w74N!vs/M!w71!sB4!w7XO!ta%!sl,!w73!%Oh'3!%Oh'3!%Oh'!sX$5!~{=N!~{AN!~{>N!~{YS!~{&Q!~{<!u-$P!ur$!~{BU!~{QP!yu?O!yu4O!yu6Q!yu?P!yu4P!yu6Q!yu<P!yu4Q!yY/P!yu1!sB4!yuXR!ta%!sl,!yu3P!yu+P!yu+P!yu+PO!%y|8!t%$!vJ?Q!vJ4Q!vJ6R!vJ<Q!vJ4R!v-/Q!vJ1!sB4!vJXS!ta%!sl,!vJ3!%Te'3!%Te'3!%Te'!sX$5!}?;R!}?AR!}?>R!}?YW!}?&U!}?<Up+03T!up$!}?BY!}?QT!y0?S!y04S!y06U!y0<T!y04U!xl/T!y01!sB4!y0XV!vg&!sl+!y03T!y0+T!y0+T!y0+TO!%|J6!t#$!u]<U!u]4V!uA/U!u]1!sB4!u]XW!ta%!sl,!u]3!%Y''3!%Y''3!%Y''!sX$5!{e9V!{eAV!{e>V!{eY[!{e&Y!{e<Yp+03X!un$!{eB]!{eI!xC'X!xC<W!xC4Y!x#/X!xC1!sB4!xCXZ!u|&!sl+!xC3!%[M'3!%[M'3!%[M'!sX$!%~[2!s}%!tk-Y!u/1!sB4!u/X[!sq$!sl-!u/3Y!u/+Y!u/+Y!u/+YO!%{J,!zJ/Z!zJAZ!zJ>Z!zJY!%Tk%3!%Tk;3]p+03\!ul$!zJBa!zJI!wm'\!wQ/[!wm1]!sB/\!wm[^!uP&!sl+!wm3\!wm+\!wm+\!wm+\O!&$923^!tf/]!tf[_!sq$!sl-!tf3]!tf+]!tf+]!tf+]O!%|w'!yS/^!ySA^!yS>^!ySY!%YR%3!%YR;3ap+03`!uj$!ySBe!ySI!wL$`!wL/_!wL[!zr%!sl&`!wL6`!wL+`!wL+`!wL+`O!&%EZ3c!tM$!sn&a!tH6a!tH+a!tH+a!tH+a!%lp$!xl1b!xlAb!xl>b!xlY!%]R%3!%]R;3!uB$d!uh$!xlBi!xlI!w-R!tN%!vT&c!w-6d!w-+d!w-+d!w-+d!w-1!#Zd-e!#DX$T!w//!#O9-!sF%!wV8!#EG-!sM&i!sM2g022mS5xQ!%fP$!sO&1Q3r!so/1JQ3fQ3g!s{$h!sO/O2O1S5y!%h=%!s<'S5zO2!$|5%!%WR&!s9$2LQ3jQ5yO!#Xk1!yu/f!yuAf!yu>f!yuY!%b[%3!%b[;3!tH$!tl$!%b[A3m!yuH!xU5g!xUBh!xUIh!xU9Q!xP/h!xPKh!xP,{!xP,!s<$S5|!xP5|!xP,{!xP9!uH/i!uHIi!uHFi!uHKi!uH,}!uH,!s<$S5~!uH5~!uH,}!zp=j!zpAj!zp>j!zpY!%h_%3!%h_;3mp+03lp+03!%h_A41!zpU!x-$k!x-Il!x-Fl!x-Kl!x-+60!x-,!s<$S61!x-4!s9$!x-%60!zN>!tw$m!twFm!twKm!tw,2!tw,!s<$S63!tw53!tw,!y}<n!y}An!y}>n!y}X4!%mp%4!%mp;41p+040p+03!%mpA45!y}U!w]$o!w]E40!w]J!sO%!w]%4!w]+!s<%S65!w]55!w],4!w]2!tN/1!tNK1!tN,6!tN,!%M0$67!tN57!tN,6!y'842!y'@!sE%!y'9!sB%!y'U!%r/%4!%r/;45p+044p+04!%r/A49!y'K!w4/3!w4K4!w4,8!w4,!s<$S69!w459!w4,8!w43!t/85!t/,:!t/,!s<$S6;!t/5;!t/,:!x;76!x;A6!x;>6!x;Y!%uV%4!%uV;49p+048p+04!%uVA4=!~@N!vm87!vm'!vj,!s9&!vg2!sE+8!sE&!vs%!sx5!sF&!s&$2!sf69!sfB9!sf,!wr3:!wrA:!wr>:!wrY?!wr&=!wr<=p+04<p+04;!wrBA!wrH!vL2;!vLB<!vL==!vLA=!vL>=!vL5!vc$Q!'m]9!vI$O5!u#$!t6$H!#[L$4@Q1JQ!'ln/vO1S6<O1S6=O1O2S6>Q1^Q!'a?%!&7N18O1S6?O2S6@!'aX$6A!%eK$6B!#Ny%!t6<2!']|$6C!t3%DQ1^Q6@!s\:3`O2S6E!tW/p!&=<%2m!sg%F!tO&G!tO&H!tOC12Q1n!tR%I!wj%S6JQ1^p,1S!sbDSO!#:T%S6K!sZ$!%~T%!s^=O!sT%L!u:-x!u%&M!u%&N!u%F2>!u%%O!tM'P!v34!wW%Q!t'&R!t'&!uJD!&@X'2S6T!wT$Q!sY@!y5$!sT$UQ1^Q2;!u4G!'ap+2S6V!s^$2!t4AC!sT'W!sT$F!xEG1Q2C!t7+1S6XO2S6Y!vG,2!yC'Z!v;&[O5!sy;3_!sj%\O2S6]!sj$!{h&!$-M0!s$/!tp0AQ!|P%!{y4AQ!{\:AQ!{Q%!{&4AQ!z`;AQ!zF?AQ!z6%!yx4AQ!yV%6!sv6!xr9AQ!x]:AQ!x>:AQ!x%:AQ!wZ%!wD1AQ!w+I!#8kFE!#8k%C!#8k;Cp+04B!tF$!#8kAG!$B9A!u7+C!x^;D!x^;D!x^;D!x^<D!x^@D!x^;D!x^;D!x^;D!x^;D!x^;D!x^;D!x^8D!x^L!sq-E!vi;E!vi;E!vi<E!vi@E!vi;E!vi;E!vi;E!vi;E!vi;E!vi;E!vi8E!viH!|GGI!|G&G!|G<Gp+04F!tD$!|GBK!|GKG!xC;H!xC;H!xC<H!xC@H!xC;H!xC;H!xC;H!xC;H!xC;H!xC;H!xC8H!xCJ!so-I!vN;I!vN<I!vN@I!vN;I!vN;I!vN;I!vN;I!vN;I!vN;I!vN8I!vNF!{iGM!{i&K!{i<Kp+04J!tB$!{iBO!{iKK!x$;L!x$<L!x$@L!x$;L!x$;L!x$;L!x$;L!x$;L!x$;L!x$8L!x$H!sm-M!v3<M!v3@M!v3;M!v3;M!v3;M!v3;M!v3;M!v3;M!v38M!v3D!{3GQ!{3&O!{3<Op+04N!t@$!{3BS!{3KO!we<P!we@P!we;P!we;P!we;P!we;P!we;P!we;P!we8P!weF!sk-Q!uo@Q!uo;Q!uo;Q!uo;Q!uo;Q!uo;Q!uo;Q!uo8Q!uoB!zTGU!zT&S!zT<Sp+04R!t>$!zTBW!zTKS!wI@T!wI;T!wI;T!wI;T!wI;T!wI;T!wI;T!wI8T!wID!si-U!uO;U!uO;U!uO;U!uO;U!uO;U!uO;U!uO8U!uO@!ypGY!yp&W!yp<Wp+04V!t<$!ypB[!ypKW!w%;X!w%;X!w%;X!w%;X!w%;X!w%;X!w%8X!w%B!sg-Y!u4;Y!u4;Y!u4;Y!u4;Y!u4;Y!u48Y!u4>!y5G]!y5&[!y5<[p+04Z!t:$!y5B_!y5K[!vf;\!vf;\!vf;\!vf;\!vf;\!vf8\!vf@!se-]!tq;]!tq;]!tq;]!tq;]!tq8]!tq<!xWGa!xW&_!xW<_p+04^!t8$!xWBc!xWK_!vK;`!vK;`!vK;`!vK;`!vK8`!vK>!sc-a!tV;a!tV;a!tV;a!tV8a!tV:!wyGe!wy&c!wy<cp+04!wY$a!wyBg!wyKc!v0;d!v0;d!v0;d!v08d!v0<!sa-e!t;;e!t;;e!t;8e!t;8!wCGi!wC&g!wC<gp+04f!t4$!wCBk!wCKg!um;h!um;h!um8h!um:!s_-i!sx;i!sx8i!sx6!veGm!ve&k!ve<kp+04j!t2$!veBo!veKk!uR;l!uR8l!uR8!s]-m!s]8m!s]4!v/F51!v/&o!v/<op+04n!t0$!v/A53!v/Ko!u7750!u74g024;p,2dsp,3HWFO!$%K&!$~F&!#|W+2S6^Q2I!s8,!&vH,9O1S6_O2S6`O!#|}%o!%;~R53p+052!vQ$!%;~M!s]&!%7\W54!sg$!$GX$52O!$Mh%!s0%g!s0+Q!s0&!%5H35!$6'@5!$6'=5!$6'5!|oH5!$6,%5!$6,;55!uQ,!yfB!'%6B!wHI!t>%!wHY7p+056!wH&5!wH+5!wH+5!wH+5!wH75!wHA5!wH>5!wH9!u:U8!u?$!u:&6!u:+6!u:+6!u:+6!u:7!$7L@5!$7L=5!$7LX5!$7L%5!$7L;59!uO,!yZB!',|B!vlS:!tg&!vl$8!vl+8!vl+8!vl+8!vl79!vlA9!vl>9!vl5f1!u7T<!w$&!u7$:!u7+:!u7+:!u7+:!%>725<!%6IG5;O1O!%6I/!s8%!%&V05<!%'A=!si1f!si>!$yk;!si1g!si3A!si+!#9f&!vR&!$qo&!sT$!$qo/5<!$dM,!sE$!$jw+!sB5!xJ$!$_?Q5=!ta%!sl,!$_?15;!wx+;!wx+;!wx+;!#Z1U5@!|}&>!|}<>!ti,!|}BB!|}B!x$+>!y`I=!y`4=!xu6?!y`?>!y`4>!si9!y`=>!y`4>!y`6?!y`<>!y`4?!yD/>!y`1!sB4!y`X@!ta%!sl,!y`3>!y`+>!y`+>!y`+>!#\h6!vL+@!w7??!w74?!w76@!w7??!w74?!w76@!w7<?!w74@!vs/?!w71!sB4!w7XA!ta%!sl,!w73?!w7+?!w7+?!w7+?!#^kS5!'8|%5!'8|;5B!tg,!}oBF!}oKB!xi?A!xi4A!xi6C!xi?B!xi4B!xi6C!xi<B!xi4C!xM/B!xi1!sB4!xiXD!ta%!sl,!xi3!%^3'5!%^3'5!%^3'!sX$5!|x:D!vJ?C!vJ4C!vJ6D!vJ<C!vJ4!'zn-!sE$!vJ-!sB4!vJX!vO%!sl-!vJ3C!vJ+C!vJ+C!vJ+C!#bGQ5!'@C%5!'@C;5F!te,!|3BJ!|3KF!w|?E!w|4E!w|6G!w|<F!w|4G!w`/F!w|1!sB4!w|XH!ta%!sl,!w|3!%_w'5!%_w'5!%_w'!sX$!#cx/!u]+H!u]<G!u]4H!uA/G!u]1!sB4!u]X!ta&!sl,!u]3G!u]+G!u]+G!u]+G!#e#O5!'F0%5!'F0;5J!tc,!zYB!'F0B!w7+!%^#;5!%^#35K!vs/J!w71!sB4!w7XL!sq$!sl-!w73J!w7+J!w7+J!w7+J!#f-0!u/+L!tk/K!u/1!sB4!u/XM!sq$!sl-!u/3K!u/+K!u/+K!u/+K!#fzM5!'JZ%5!'JZ;5N!ta,!y>B!'JZB!va+!%WP-5!%Wl05O!sB/N!va[P!sq$!sl-!va3N!va+N!va+N!va+N!#gn-!tf%P!tf/O!tf[!sd$P!sl-!tf3O!tf+O!tf+O!tf+O!#h\K5!'N5%5!'N5;5R!t_,!xGB!'N5B!v@%!%RS-5!%RSZ5Tp+05!#3=&R!v@6R!v@+R!v@+R!v@+R!#iJ+!tHSU!vU&!sn$S!tH6S!tH+S!tH+S!tH+S!#j5J!'Q%%5!'Q%;5V!t],!w`B!+{uC!uzRW!tg&!uH$!%N0$2H!+5I$5WO1!+3e-!s6&!+&aL5V!+&a%5X!se%!y6%4!s3$!'~}=5Y!+9NM!td%f!s0+g!s0+Q!s0&!wkI!'T$%5!'T$;5Z!ti$!uE$!wkB!'T$?!s<%f!+9N%5Y!w'2Z!w'SY!w''[!se%!w'-Z!w'?\!+9NK5[!tbSZ!tb'\!se%!tb-[!tb?]!+9NK!tb%f!s0+g!s0+Q!s0&!xeI`!xe&^!xe<^!tg$!uC$!xeBb!xeG!vt,]!vtS]!vt'_!tf$!vt/^!vt?`!+9Nj5^!tP'`!tU$!tP/_!tP?a!+9NI5_!xD+_!xD+_!xD+_!xDK!'=/%5!'=/;5!ww$a!uA$!xDBf!~'I!vbL`!vb'!tQ%!vb/b!vb?d!+9ND5c!sg?e!+6SG5c!wI+c!wI+c!wI+c!wIK!'5g%5!'5g;5!t2$!tA$!'5gA5j!wII!uy$e!uy?h!uyIf!uy+f!uy+f!uy+fO!$#4$5!'yB_!&>E3\Q1^O!&H`&!$wC$a!&H`A1^Q6?!&K1%!sX%b!&Hkh!&K1$!sy%c!&>[B6a!&Uo3>Q34!v5%g026aS6!&U,&!&I+&g027>p!&Ui>!&IK$6eO3g028JS6!&[_$CQ6eO3!xK%2!$'E$!#Q8%g028gS6gQ1<f0O2S6h!vl%6hQ3aO2O2S6if4f1f2f1f0O2O2i2?2Hx!y^$?!s+$2Q1=Q6i!yI0k!yI1!sQ$1122g029!x}$j!xh++05ip+05G!$,_-jQ22Q1^Q2M!sF$!yR&:!yj$k!sa/jp+05H!sa/kQ1}Q1^Q!+;;/T!sR$O1O2!so$<!ts$l!so/kp+05I!so/l!$~2'_O2S6jQ1^!sx+!sl$=[!sP&m!#U#;lO1p+04aO7!s~,mQ2FQ1Z!%-d'5!%DR$5g02>h!sJ&n!sx<m!sx%b!sx/nQ1x!ui'!&dB+!%/T25!%Ci'!u|&@4!sf&o!t<<n!t<%c!t</oQ1`!wb$Y!sK,!u6&AAQ1K!w{&o!sa$5nO2S6kQ2JO2g02AcS6l!y=$CQ!s<%3g02BFS6m!s6&2O2Q6m!sm+60!sm%oO2!sD$Q2vQ!sh+!sK+1!sK$60!sK%3!#6hE6!$/L%6!$/L7vQ1Bf2g02BcS6nQ!s%1!s\%1yg02CeS6o!w@&!wCA6!%=q'O2S6!tH$!$,#$3Q1~Q!sk0!zs0!s^$2S6q!sX0gQ1`O1S6r!s`,!wT'!t7%S6s!sW/2G!sO$Z!vP$P!sO1t!sO03!sx'!vy'4!vy%!sG&S6u!t~,!{s+2S6vO3Q6un010!s#$20101!#:<>6!$2x@1!xP32!tU%1!xP&S6wg02DbS6xg02ECS6yg02FKS6z!zd%64g02GQS6{p+066g02HUS6|Q1CQ2xQ1C!{J%x!t2$Q!s9'!#9p$!s='!{y&!sC&+062!s@'!xXA3!%/{&}O1S6~O2S70!s`-!xM1!&jf$7!t4&!wc,!,sF$7!tA'!xL+!s>&3!s>'M!s;&!s6&!t+,yQ1CO1O3S74O3!s$5g02I2S75!s0$J9S76g02K<S77O4S78O3S79g02L@S7:g02MHS7;Q1V!s%o5[O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VQ1wQ1^Q!uW+!s=%WO1S7XO1S7YO4S7ZQ2xQ6yQ7:Q7;Q!so%[Q1|!s`,!sS%\O1S7]O4S7^!sX%g02NPS7_g02OXS7`!se$!tQ$aQ1TQ6\O3S7bQ7`Q7[Q6_Q1LQ6!v3$cO3S7dO2S7e!tJ'_Q!sP&!u&$!sH%fO2S7g!tl-!s}$1^g02P^S7hQ7Vg02QfS7iQ1!ul$jO2S7kO4S7l!t#-`g02RnS7mQ7kQ28O2S7nQ1rQ1!,zo$!-#c$7oO3S7pQ!tf%q!se-pQ!tX%r!tX-!sf%!$,&%7iQ2JO1O4S7s!v8+T6S7tQ4gg02U>!sI'!sQ/u!t1-f!tE&v!t1-V!uc%!x'-!wG$wO1S7xO1S7yO4S7z!v=06X!sX$hQ7m!s+$VQ7iQ1|O1S7{O2S7|!uu&}!s>$rO1S7~O2S80O4S81!vQ/Q7}Q1rQ!v4$82!ux%83!sH,82!u%%84!tO-}!v4985!sJ'u!uV1|Q1Z!yK$wO1S86O4S87!tS1!u=%[Q!xH$88!u5%89!ti,:!ti&;!ti-:!ti&<!t<,!sY%!ti6=!ti7[!wA0!w4$8>O1S8?O4S8@!sP'tQ2{g02V0S8AQ8?!u@$WO1S8BO4S8C!u@:iQ6_O1O2!uB&D!uB,E!u-&F!uB-E!uV&G!uB-D!uB:H!uB4!tI2{O2S8I!tG&J!tG,K!tG&L!tG-K!tG&M!tG-J!tG:N!vc96_!vc,!v^%OO1S8PO4S8QQ2yQ6yO1O3S8RO3S8SO3S8TO3S8UO3S8VO3S8WO3S8XO3S8YO3S8ZO3S8[O3S8\O3S8]O3S8^O3S8_O3S8`O3S8aO3S8bO3S8cO3S8dO3S8eO3S8fO3S8gO3S8hO3S8iO3S8jO3S8kO3S8lO3S8mO3S8nO3S8!v4$pg02VbS8q!#<f&!#Eb%70Q70f5g02X0S8rQ1CQ7!'vg$!#D'$pf0O3i2@1zpB012@S8s!#O@%!#Kw$!#NN3y!'$GI!+$i'{O3S8tg02XNS8uQ8t!#NQA!tV$!+#^$;S8v!tV&!#?n%Jf0f1O2S8wQ8wO3pB!'wy+S8xf0!#>F5!%Yb+8y!#>o+O2!#O\$!s+$:S8zg02Y5S8{Q70!$RO%2UQ6?Q3f!'%>$8|O2S8}O2S8~O2S90g02YUS91Q70Q8~Q5P!#O9%2JQ70O2S92Q2I!sC%O2S93O2S94Q2HQ!s?+!t5/6?O2S95O2S96O2S97O2S98g02Z8S99Q92Q93!s+$7g02Za!s1$2Q4fp-0Q9!#Dc$5S!wz'IQ1Cf0!#O|%!s4$Q1Cg02[GS9:Q2I!#PR%1i2A1y!sM$A!sS%S9;!yH%!#TF%70O2Q8~Q96g02[eS9<!wU'!s%-27!t=/!s19!sJ$!y$$f!tY%\KS9=!tg+\nS9>Q27!tg&4O2i2B1m!sc$Bi2C1n!s1$CQ1dQ1d!'06&dO2Q8}Q95Q!tf9U!tfFU!tf/Q!ta'Q9>Q2U!t\,!tW%!tR&!wt$Q6bQ8|Q6?g02]RS9?!#X9%!s%%3f!yN$!tA85T!'&H&ff0!zG%!wA%@Q!#Xa$6bO<S9AOBOBO<O6S9Bg02^7S9CQ6}O1S9D!%aM&!yo$EQ9CQ3iO1S9F!s?&3jO2S9Gg02^\S9HQ22!%O2$9I!%Z8&2O2S9J!s4'!sB$K!s4':!#],&!s+%S9LQ9H!%T8'9M!sN&1xO2S9NQ!s_+6M!s_3Og02_MS9P!{N$8O2S9QQ!'#}%dO2S9R!tB'8O!'$>&!t3%S!so1T!tB'!s\$UQ4Fg02`5S9V!t$%f1O3pB0000i2D2Ha!vq$DS9WQ!sS$Q9!'H6+!s>$XQ!tb%3JO2S9YQ!tW+3J!tW+3K!uE3Z!st'!tD$3J!tD,!t>'[!sH&!ss&!sh/!sF$\!tF&4!wF$]!tF,42!tF+!+-//!tF$^!tF042!tF5_!tF0!+-q1DS9`!tF&1|O2S9a!tF,1|!w?,S!tF3b!tF01|!tF5c!tF0!sh0!sF$dQ9HQ!%\e&9e!y?'FO2!yM-G!tF3f!t|&6_O2S9g!t|,6_!t|+6`!s\3h!t|06_!t|5i!t|0!sh0!sF$j!tF&2[O2S9k!tF,2!'5g+2\!tF3l!tF02[!tF5m!vD1\!tF3n!tF'NO2S9o!tF-N!tF,O!tF3p!tF1N!tF5q!tF1O!tF3r!tF&!#9m$s!tF,95!tF+96!tF3t!tF095!tF5u!tF0!sh0!sF$vQ9H!%\N'9w!tn'FO2S9x!y/-Z!tI3y!ye$!%du%9z!sN'@!ye0A!s\3{!s\$!%`z%9|!sN'Q!s\0R!s\3}Q9H!-Hc'9~!sN&1}O2S:0!s_,2@!s_2:1!+:'$!+:-+!s%D2xQ4Gg02`YS:2g02aES:3!#;_$anS:4Q1CQ7BO2S:5Q!s?$Q!s:&AO2S:6!s:01\O2S:7!s4'WO2S:8O3S:9O3S::O3g02bWS:;O2S:<!tI%Q:2!s~1DO2S:=!s~1]O2S:>Q!ss%?O3Q!si%@!si'!s/+<!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!#QF$!#dz6!s$~!s$~!s$Y!#T>+!+Q<$!s+5IQ1Cf9O2S:Af=!#|5&O4f=!sG0:O2S:B!sG/O4f2!sI'!s:%f5!sY0<O2S:Cf7!sY/S:DO4f!t\2!sd&4!sd0;O2S:E!t?23!sY26!sY0=O2S:Ff8!t?1GO4O4!+SdC!'JwA4]!+R}%2>O2S:H!+QQ&:I!+X1+!t$]{!su+J!su`:H!su2K!tlg!+Um$4O2S:L!t$+M!t$`!#[;%{Q:LO3Q8u!s7&:H!t<&3NO2O3S:N!t>+O!t>DQ!tU\!uW%RO2S:PQ!+XZ/mO2S:QQ4|O3S:RO3S:S!v1-NO2S:T!#]<'!t8E:TQ4pO3S:UQ4]Q:P!sa&O7S:V!uV~!uV%!~A$WQ4[O3S:!xH$!u2J!t|&W!t|-Y!t|w!tc&P!tcIS!tc4Z!va|g02cCS:[!vl-nO2S:\!zm'^O2S:]O3S:^Q!s-%_!w#U!+_:+S:`!w#x_!w#U!tc/a!tc~W!tcIX!tc4b!#47`!'iW$PO2S:cQ5YQ:]!#3y'd!t$DR!t?U!#6R%Y!t4+e!}yHYQ:NO3!sa$a!s7$bQ10Q1pO1O3S:f!st+gO7S:h!u/}!{8+S:i!+fa:?O6S:jO7S:k!tW~!yG'S:l!tW;@O6S:mO7S:n!#:Lf!~W%tO2S:o!s4'!-xH%2S:p!we%:R!tf+q!#<ke:o!su+r!vkz5YQ:p!t4+s!vk;AO6S:t!+r1-!x&\!#r8'S:u!sVA8tQ5Y!{Y-<O3S:v!~\-wO8!s$E!#sGFi2E4__x3!s4$Ei2F4__x4!s4$Fi2G4__x!sV%Gi2H4__x!s^%Hi2I4__x!+mu$Ii2J4__x8!s4$Ji2K4__x9!s4$Ki2L5__x1!#^<$Li2M!s5$!+}Z$Mi2N!s5$!#lS$Ni2O!s5$!t^%O!s+$!+o%%i2P4__p!s@%P!#\2TLQ2J!#H+$x!s3&2O2S:yQ2Lf=f!&[,%2Jf6O2S:z!#vN+5f7O2Q1Jf?f@O2S:{O3Q4jQ!+kR$>Q2Uf:!+s0$:|O2S:}f?O!+p7&?!&Db$:~f>O2O2!s]/3PO2S;0f@!sS+@!sS%;1!sS3?!sS&2!sS02Uf<!tF%;3O2S;4f?!s]0Q1Kf?f>O2S;5!s,%6fB!sf+B!t;&7Q;5!s]4@f?O2S;8!s,%9!s]02Uf>!tE&:O2S;;Q;8!sg4A!vH$;<!s,%=!tF1!uB$>Q;<!$V_$IQ1PfAO2S;?!#xn'f<O2S;@!sZ&<Q1JfGfH!$[,$K!$W>&!sP%GO2S;AfJ!s:/FO2S;BfL!tD+CfAO2Q2UfD!+u=&;!y#'DO2S;D!sb$IQ2JfCO2S;EfP!sv-!u-$!s?%F!u$%;FQ!/%1$S;!+Lv2!s+~!s+$!+v_0E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!+wI%!s+$Pf0Q2Lp+06L!$<_%!'K8%RQ3bQ3kQ3j!$>l+!$<p&!$Na-K!%R2-T!sg&!$>&+MO1O1S;H!t0%!$#o4M!$#o';I!$#o+fHfIp!,Dx&Bp!,CA%3=p+03>p+03?p+03@p+03Ap!'gW%4@p+04Ep+04Ip+04]p+069p+06:p+06=OR!$$k$i2Q8__sat22!+yo$Qi2R!s8'6!s8$Ri2S!s8'7!s8$Si2T!s8'8!s8$Ti2U!s8'!$%g$Ui2V!s8&3!$R]$Vi2W!s8'1!s8$Wi2X!s8'!$&K$Xi2Y!s8'!#7X$Yi2Z!s8'!#7d$Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8&4!u&%`i2a!s8'!u&%ai2b!s8'!u&%bi2c!s8'!u&%ci2d!s8'!u&%di2e!s8'!u&%ei2f!s8'!u&%fi2g!s8'!u&%gi2h5cstr!t[%hi2i4cstr!s4$iO4O3O6O8Q2jQ4H!-ur$;JQ;JQ!%Kn%?Q;JO1S;Kg02cfS;L!$1o%5!/:5&2dfS;MQ!$G`$7Q!$G[a!$F$&6p!s/'q!s/'t!s/'sQ!$FL-4O1Q!$F38Q75O3Q76Q77O4S;NQ7VO2S;OQ1wO2O1Q1^O4g02ejS;PQ;Jf0O2S;Q!%NB&g02fLS;Rf0O1Q;MQ;NQ7YO2O3O2i2j2bspB012jO2S;SeQ!$Jg+Q78Q7ZO4S;TeQ6!$7`$9Q7^Q8oQ!$5M-}Q1^Q71Q71f8Q!$5H%1!v3$!$5H$qf0O!#=<$@S;U!$5C%8vQ8xf0!~u&5!#3G,O!$3/0;VQ8{Q71!$24$;WQ91!s4%!,3=-!#>9A!#d;%!#qk'!#rt1<O2S;X!#qt0YO2S;Y!s:1!$:y$O2S;Z!#r5$;[O3S;\!wi$:;O2S;]!t:4!#rt'7!ss1XO2S;^!sn&_O3S;`!sl+a!sl&!s/,]!s/4!sJ~!sJ&!#u;2CO2S;b!s:'!#vD07@O2S;c!s:&!vk25[O2S;dQ!vH%S;e!{<&!uc%f!tX<!tO+!t#+!t;&?O2S;gQ!so%!sm&h!u+:>O2S;i!tJ$!sP&j!uq=j!s/4!sJ>h!snah!t:O!t^k!yU~!yU3!sJP!w|21!yH$kQ;_!w|+l!sY'l!skE!zG,d!s}1^O2S;m!s}$O3S;n!t++o!sr'o!u==!sJG!tt>j!ua4!#4501ZO2S;p!tk$S;q!ti+r!s^<;gQ;n!{i-s!t9'!yq5!u25j!sJO!sw+!t1+r!sn<!wL,!#32'5Q;`!tv-t!st4!u#~!u#'!tC+!#3v'!w{G!xkP!y7\!#wI~!#wI~!#wI~!#wI&!#u8%2!#u{4IQ1Cf6O2S;uO4S;vO4S;w!#vR98!sU&5O2S;x!#v@-!#v6,8O2S;y!#v6-S;z!sa+7O2S;{O4S;|O4S;}O4S;~!,K4Z!#cqG!#q9$:o!#q-$<0O3S<1Q!#q-+zO2S<2!#gWG!sz%<2!#q-$<3!#eS/O7S<4!#q-|:\!#p{$<5Q4]Q!u#+S<6!sdA!tt%:\!tt-7!ttw!tf%!v++!sSB1!tc48!vY~[!s+$!#|c'CO2S<9O3S<:Q!s-%;!vr2<!vrG<:!u5-=!vrx;!vrT!tc0>!tc}!x&+!y+G!tc0?!#i?_!}q&!,T<'<@!sua3!su2A!sua5!su2B!su`!#sK$<9!su+C!#k|v!#td$4oO2S<D!wu0S<E!toB]!uf2FO7S<G!#q_|!}Z-H!#mr::O6S<IO7!tTZ:e!t#;;O6S<JO7S<K!uX}!|g+S<L!tW;<O6S<M!uXF!#5rD4{Q!#ss&<0!tH+N!t$C!$2yE!v|:!#rq;=O6S<O!uK-!#qEF!#qCF!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!#oy-!#oq$i2k4__p!#qk$k!#XoG!#mr'0Q2Uf3!#l?$<PO2f7!#jS'7!#m9$<Q!%4}$!sZ,7!#l2$<Rf8!sS+8!sS&Sf7O2S<TO2S<U!sY,8!sY&Vf2!sY+2Q2Uf5!tI&WO2f!#m^48!st%X!s,%Yf:O2S<Z!sf&:!tA&[Q<XO2O2S<\!sc09f8O2S<]!s,%^f4!tH+4Q2Uf7!tH&_O2Q<]!tI4:f9O2S<`!s,%af;!sd+;!uB&bQ<`!tF%c!s@&6Q2Uf9!s~&d!,ca%!sB&>!t|&e!,k7$<fQ2LQ;0!s4&g!#on%=O2S<h!#n8%4oQ;!'Km$f?!sN&i!#oM-BO2S<jfC!s:%;@fE!sD/CO2S<kfG!tP%:{Q2UfA!tj&lO!#uC&@O2S<m!#oe+!sz$nfK!#oe1A!s?%oO2S<pQ2IQ<o!#oh%!#oY~!#oY%!s+%!#o_T!#oA/!s+$k!#oG'4!#eZ%5O1O2S<qQ3RQ3[Q3b!%80,!#o>7!sc&!#cL3p!,T,&fp+02gp+02hp!,H~&jp!+Lj&Ip!+KW&hp!'b\%!'Sp$5!#no&!%JU$bp+05eOM!#dI-!#if+!#i^-;KQ!#iQ2!#fs&[O2S<rQ1|!#g['Q!#gL+Q!#gG0]!#gG$!#gA'<s!#gA3^O4S<t!#gA-eQ8n!#em'!#3s;!#RV$!#Wu+!#dG&;k!#d<$<u!#V$&<v!sS&!s/~!s/~!s/~!#V1i!#SyH!s+$;{!#Rw/<wf4Q;uO4!$KM-!s_&!#Sb&;zf5!$Jb-O4!#S5}!#Rq$kO2S<xQ:RO3S<y!#BV/!#M/Gx!#?/'zO7S<{!#OA|4{!#Rt%|!ttT!$K_'O7S<}!#M@w|!v+0!sSBy!tc4~!vV}!$Dl%Y!$DN$=0!s-&1!#H20=2!vgG=0!u&,=3!u&w!tf&!vgO!tc04!tc}!$R=+=5!x|G!tf06!#H5C!$C|C!$=nD!$=A[:sQ<IO7S=!#K-,!z/fcO3S=8!%WU&\O2O3S=9!vj$!~1+!sB%_O2S=:O3S=;!xhH!sf27cO2S=<O3S==!t,,!tI+1TO2S=>O3S=?!x2+@O7!#K,~!#K,%!#JbF6Q2Uf4!#E1$=A!#Jb+<Qf6O2S=B!#J[-2Q3P!#Ib$!sI$Sf2!#J{03!#H+$=C!#J{/2Uf6!t/&DO2S=Ef3!#I$33f8O2S=F!s,%Gf:!t1&[Q=F!sS44f9O2S=H!s,%I!sS'1Jf:Q2Uf8!t;&JO2S=KQ=H!sg45f:O2S=L!s,%Mf6!sg+6!u8&NQ=L!$:A,;O2S=O!t3'f9O2Q2Uf;!t7&!sX$QQ:x!#HY+!sW$RfAO2S=S!#Kb0!$N7$=T!zS$S=U!#K]$6_O!#Mt+;!yk$Q1JQ=T!yW$O2S=V!#H~c!#HTUf0Q<q!$8F7!$8=45!#H/%!#HK+!#G}Ch!#GZ2C!#GZ-!vV,;MQ78Q7aO2S=W!vW&X!s?-[O2S=Y!~%&Z!vf'Q=Y!}T&[!s4$W!}C&!se$]O2!#GK3eO4!#GH-gQ8m!#GHT!$$X$=O2S=^!#zx3!#Ge-!s/%p!s/'Y!#yC$=!s'$`!#C{':!ya$a!t53;mQ!#HI+=b!sE&!s/,a!s84!s/ba!sAX!s/~!s/@!#H@w!#t_-!#Gd6;{!#G_~Q1CQ<2!#GT$=c!#>S/!#:NJpO3S=d!#B[/O7S=e!#Elw5!tqN!tc%!#q_-=f!tcZ!#tWB!vY%!t90g!t9Z!#BiB!uL%!#Bi/h!t9[2!uLG!t90i!#Ed|!#qLO!tc0j!#Ea~!#EaL!#EBa!#Dv71wO2S=kO3!v:'=@O7S=l!#Co~!#CoM7Q=AO2f1!#;c$4uf7!#AM,<R!#fZ/3`O2S=m!sI1V!#BM$n!sL&9Q!#CT$o!#fy/=G!#f%/3`O2!#CH0=I!#ed/!#C'$p!#C'0=M!sJ'<b!#Bf&=OQ!#BA$!#B,'!#Ap&1w!sG%!#AV~!#AVA!$Rm0!#AQ=!%t1-!#AVk!#A@/VO2S=q!zK&r!#A@+q!#A@%sQ=!$Wc$=t!#A53gO4S=u!#A8-lQ8l!$Iu/UQ1^Q1`Q1`p+05n!$Ix%1`!s+$!$^s$`!$Ix+!%X:+!%X73J!%X7Q!#MX$vQ8uQ=!$d:&!|TA!ta-Jf0!#D%%wQ=!%X#'f!,x&+O1S=x!vy08{Q1`Q8~O2Q91!s1%!uDI!#RZP!$ooBqQ4]Q!$oQ+=yO7S=z!#4k+!#xN[!vc+S={!#5CAvQ5YQ!$hO,!#4mB!v@$!#o0&0O2S=|Q!-\]$3KO2S=}O2S=~!#na/!0pQ%>0O2S>1Q2IQ>0!#nb2!wx1p+04!$PL1!#k%SaO2S>2!#Mw$!#k%Bk!#k%0!|J4lO4eS>3!|J-qQ8kg02gIS>!,ue,3!0:%%PQ1`Q6j!&&\&!}S$>5!#mw'^!z'I!$&eVY!xm1>6!xmG4!,I>&!}+G!xH$f0Q=wO2S>7Q2IQ=wQ4s!x=&126Q!||1S>8!#31eY!#=',YQ=:O3S>!$-R'>:!u-FLf0!#33$6_O2S>;O2S><!z9'p,1SO1!u,1=!#58n<O3S>>!u;$\!#58K!#<7$0!yW&?Q4k!w&'!u$9@O<!#S]3nO2S>AQ7oO2S>BQ!#SG&!#S<$>!+5f%>CO2S>D!{a6q!#S<0rQ8jQ!{Y1!s21`Q1xQ1!+7-,!u2%E!{c+JQ!x~wkO3S>F!x~+G!x~O1!{0$HO2S>I!{$:J!u$e!xk&q!xkO>?!|g$!tc:K!x\+>BQ!#>M&=sQ>CO2!x86rO4eS>L!x;-sQ8ig02hdS>M!#>D+!x<0p+02j!#Xu/!#;eoTO7S>!$2G+:e!-ozHS>O!t\'HQ=|f1O2S>P!#:3%!s3$Q!#C~37S>Rf0!$#-/+041O3!vs1S!xX&!&AC`!,eN$p!xZB!%[n%3`O2!&A@&!s+$>S>T!#?v_!#M9,!#?gD!%0M-6IO1O3S>U!#8_&!#>LE4tQ2LQ4u!'F&+!sl$2S>V!#=w>3I!$gE1>WQ>8O:!#=yMnO2!-nQ$!'1,'!#={>!%ze%2O3S>X!#>'=s!|6$Y!|6-uQ8hQ5V!s|'!#6V$!su'S>ZQ>ZO3!sn4u!sn$[!sn-vQ8g!%xpK!#ZKm|!xU$!$I8H!y&&!#y9,>\!#SU_!#5N$!#q4I!#ps$!#7o,]!zBE!s+$;Q!#Rp-4mf0!#Ri%!0ES$2S>^!#S4+!#:3&_!#Ro$!#kd/2!#kd&f!11y%>`O2S>a!{11!s+$;!#<s$!{;/2fO3S>b!{>/!#O-&s!#<i-=rO2S>c!z<6v!#<^0zQ8f!#Nb/`Q1^Q73Q73f4!$qY&3Q!#L|'6s!#N_oYQ8u!yP/!wN?S>d!tV+f0!tU%1!s>$ef0!&=U+!+Y`$>f!#@J0Q8{Q73!#NQ'!s1$!#NQ~!#NQ:Y!#L}/S>gO7S>!#`f+>h!#M6I=|Q2If!#LU$S>!$=s%>QQ2If1!#Lj8>fp+05`!#Ld[O!#LYHy!#LYAzO4eS>j!zA,81Q8e!zA/!'XD&Q6[ft!zA&6[!zA-[!$xt,>k!&Ve&[O2S>lQ8{Q6[!$xP$>mQ91!s4%g02j9S>nQ2F!&'U$>o!&SS&CQ6?!&Fo$>pO1S>q!s<&2FQ1J!&+0%!+MJ$!s_%rO2Q8{!s6,s!&H2+S>tg02jZS>u!sF,v!%ul&!s4$w!#Qp+>s!#xp$>s!sB$!ww'S>xg02kAS>y!sk,zQ2I!tv&2S>{!#xy%6?!sk&LQ>s!&O@%!sk'|g02khS>}!sk,~Q>p!uS&>r!ui$!sS&?0g02lNS?1!sS+?2!sS-sQ2F!sS,3Q>r!s=&1C!$|I1Q1C!s%?!#pq$!#uD2EO2S?4!s:'!${L&;kg02m4S?5!%$#$m]S?!{d$6?O2!$>=$?7!#px%:;O2S?8!t-:FO2S?9!s:%g02nFS?:!s1&o!s-%oP!%E'&?;Q:=O3S?<!$nP+!#w,'?7O3S?=!tC0>!tC&!s/,8!s/4!sJ~!sJ~!sJh!wR+!wG'Q!vx+;X!vo&?!vm-@!s^F!$wY'i!wa,!#zv'!sy%A!#w,,!t#%B!u==!sA+@!sJ=@!sJ~!sJV!v=>!%&M'!vF,g!vF6!s/&!%-6&;!$#T'ZQ!|e'!s$1!vf&!}{'!vol!snGC!snF!x'~!x'X!v>b!#3^~!#3^~!#3^{!${@~!${@~!${@~!${@&!$,+/:!s6&:Af:!%r%/2Q;v!%ri;3Q;xO4S?D!sf+!$,r%y!sl/!sC,!s]&7Q:B!$-6$O4S?E!#G]CL!#OGT!#X;$!&rM'S?F!#o$e!$Ok%oO2S?G!t$+H!saA?G!tX0O7O8S?!%t=D!s=8g02onS?J!u7U6cQ8uQ5X!tT'6S?K!#Z-I!$E|$P!$#Z&|O2S?LO3S?M!%rp+!%#1$6cQ4YO3Q?GO3S?!%rs&O8S?!%ru}<2Q<0O3S?PQ!%jTL!uK,pO3S?QQ!$3g1?R!u#w!$,t$!tqJ!tc%!$2T-?S!tcZ!$3gB!vY&!t9/T!uvx;!uvT!${g-?U!uv[<!uvG!t90!%x6C!$}Da!tA%!$xn+?W!suaQ!su2X!u6D!$|oC!$|BD!$zn~!y<+S?YQ!$wyG!t99<LQ<OO7S?Z!w#`!#37%LQ4{!$xb2?[!t$C!&&dE!%m&[!$Y]+?\!$y7:>O6S?]O7S?^!tW,!#;L\!#u6&4^O3S?_!tN+!/\zA?_!$'\1S?a!$9`6O!$9p~K!s+$L!s+$!$zt/!#W4J!#Z',f:O2S?bQ2If:!#Z+/Q>pg030RS?c!#XN&d!$27+:!&Sk$!#[n&f2O2S?ef;O2S?f!#Y$+g!#gA+9Q<WO2S?h!$Vc+f9O2S?iO2S?j!sO/3PO2S?k!$y60`O2S?lf9O!t9$m!sV,:!sV&n!tL%o!sY+<_O2S?pf:!sY%q!$<@&af=!t#+=!t#&r!$z7&?s!#}~+1Kf;!v>%t!s,%u!s`0<dO2S?vQ?t!s`%w!s`0<!t]%x!s,%y!tB1!u#$zQ?x!s`%{!s@&?Q=!s@$|!${L-A!tq&}!s;/@!sj&~!${'$@0!$Y$%?O2S@1Q!${S+<!sY$fA!/aF%S@!${5,EO2S@3!${5$HQ;DfI!tC,!%o^$UfB!%l+&@4Q<jQ2HQ<nfMO!%kp1!$$z$@!&Sh%@5!${/~!${/6!s+%!%kn`!%k\8;!${;%<!%k\+f2!%kXR<!$?n$;f3f7f8p+02lp!/:J&np+02op+030p!/0^&Op!-4=&Qp+03op!,O}%!,Dh$Lp+05hp!'::&lOO!#iO-!s+$0i2l1q!s1$li2m2H!#3{$mi2n2H!#i~$ni2o2H!#mA$oi2p2H!#{o$pi2q1H!s1$q!#jCL>2Q6X!#jCD80!${y1@6!#jF281O4S@7!#qa,83Q8d!$/A>2FQ1xQ!$/0/!$7m~!#94,?LO3S@8!#94&@9!sdA@8!$7{[!$/v$|O2S@:O2S@;!|w$:!$8,?@<Q>JQ!$-L,!$4&+}O2S@=!$4&$@>!$-b-1JQ@=!~-&?!$-m683O4eS@@!wg-4Q8cQ!$<]82FQ6jQ!$<Q/@<Q>=Q!$5i,@>!#wh-@?O2S@A!tG64!#wh/85Q8bQ!$0-9!08y$jQ>SQ>TQ>WQ@<!$%7O}!$%7;!$$p>85!v9$B!$$p0aQ!$$:-87Q8`!#rT-!'BO$72Q72f6!#yo&2Q1!#rT't!#yo3>dQ!#xI$P!#xI/@C!#xI52!&xG3ZO1S@D!#7{$E!#xd%2Q@E!$3Sa:e!#DOZ!/~OBY!&0g00Q1:O1!$UG'S@FO7S@G!#DDB:eQ@F!$r_$!$4xF!u~&=|!/vv%If1Q!2'O&HQ:yQ2If2!s8&!#9~97!%5Q,@CO2Q@Cp+01jp+05c!'Mp%!#z,W!%3c%Z!#6h>6!#z,@87!zi$H!zW-;Q8_Q>4!$GO'!|]/2!#6`+^!#6`c!$FzI\!#5}P!$Fp+k!#5i+!$Bl7@I!#5n:89O2S@J!#5n%K!#5n2J!#5n%L!#5n7;!vp$M!vp-<Q8^!vp,!#5i'2!#5i+^!#5i%I!#5i2K!#5i/LO2S@N!tB6<!#5i0=Q8]!#5i,!t@,p+03!-x~&>OQ!$<_$!1ot$!,<x$!v?1O!$<Zm[!#Xx'!$<Z@P!$<Z3@P!$-#_!$cY,!#3e?\Q4]Q!$<GPlQ2LQ4mQ!$<74!vq&3J!$,E0S@QQ@I!#9yN89!#9yX=!zD$R!#9y0\!#9y0@Q8[!#9y/!'Wv+!'H~$!s0'f9!#:/%!sB,!#:6'!&&/'!$,k,@S!#:@2!%Cx'!}92TQ8{!s|-8~O2S@UQ91!s;0!#:1/!s%;!#p8$!#xg+:!s+$;Q;iO3S@VQ;[!#wj&@W!sS&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#w'~!#w'L!#u[7?D!%Du2yf9!%Du,@Xf9!${k%!#uY';vf9!sZ0:A!sZ1Y!s5/O4O4S@Z!#6pC!#6e>!%81'4{O3S@[!#r%/S@\!#j5Y!#cwE<x!%rD&L!%rD$@]O3S@^!#p>/Q<zO7S@_!tU}:]!%Ec$@`Q!%EcR!&[/'O7S@!&]pw!tc&!%AzH!vY%!tc0b!vV~!yO$<9!#zX&uO2S@cO3S@dQ!s-%e!voT@d!u2-f!voxe!voT!tc0g!tc}!x#+!y%G!tc0h!#n=_!%nn$@!#r>'@i!#o4e!y'&7O2S@j!#o?'@!&dH'@k!t3`!#mD$@!/<F&S@l!u&a!#R%4o!#R%/m!#SJY?\Q<JO7S@!&at+>h!#nK~!#nK17!#n3B!#mO$K!'Q`$!$JT$@o!#l3+8!%%]$9!#hO'9!#il$@pf8O2S@qO2S@r!#l0&V!#mZ,8!#Wo$!#k}&?kf:O2S@t!sn&:!%%f$@u!#mP%@v!sk'^f<!t<+<!t<&w!%he%S@x!#mD+<O2S@y!sP+=JO2S@z!#mG&@{!tH'u!sw1PO2S@|!#m4&@}!%&&+2If:Q2OO2S@!$w6$I!&Y6&A0fD!#kT%@Q2If<!&WZ&A1!#jF~!#jFI!%E,=!#is=!%&c'!#J&'f2!%&aSd!%&f$F!#Jc-!#Y&L<r!$T1G8?!#hl1A!#Mu4@O4SA3!#Sz-CQ8Z!#Kn2!$auT!#A7E!#^|9!0XLB{Q!$bB-SA4O7SA5!#RzI!$\U$!#}5'A6!#3FO!~t-@o!0V[&!0R&$O2SA!$VE%f2f3O3SA8!ze@7f0!|7%!#Q+$2!yj75eO5SA9!y;/!xV'!#Z}$?O2!s1'BO2O3SA:!xP4C!#YI0FQ8Y!#Zb46j!#Zb3!#^O^:!wMA>9!#^OW<Q2IQ>;!#^ODA;!#\m1!#^O+DO2SA<!#^O$A=!$zC1A<!#^O$A>!#^O7F!vh1GQ8X!#b>96j!#b>3A;!#`31A=!#_u-!tA:G!tA1HQ8W!#^N56j!#^N$@OQ@PQ@QQA;!#Z9OD!#Z9XH!$gh0uQ8V!#Z60LQ8U!z&51}!z&o!#tRI!z&R!#t>+!z&D?!z&<JO2SA@!z&&A!z&3!2ra%AB!xg8L!xg1MQ8T!z&:1}!z&5?!z&3A!z&0!tA9M!tA1NQ8S!z&61}!z&3?!z&PJ!z&YN!z&4R!z&1!'qu'!$gh/!+8W/!s/+f7!#a=%!s@+!#CY'!sI+!#tR:!&ai'!#tI3!ss+!$mr&!s7-!$dLJ!#Z?$!%YU+d!$Z=5;[O3SACO3SAD!#a@&AE!sa&!s/]!#[X8!#Z@1!%Vz,?Df8Q;|O4O4SAF!#>NB!&GmD!&DCD!$B}D!&@nD!&@AD!$A{f!$@F:IQ<FO7SA!$BBC!&;zD!$@0}?\!$B{0!#N8~!#N8,!$=QQ!#50$=Nf7O2Q=BO2SAH!$9h/6f5O2SAIf5!%mC-QAI!#C4$J!sS07f6O2SAK!s,%L!sV+VQA!1V0$A!1]k%f3Q=D!&6V%SANQ2LQ?l!s4&O!sY$b!s4&P!$9z%:O2SAQQ2Hf?Q2Lf<!$9q&AR!$9''f8O2SAS!&~a$!t4$;f:O2Q;!so$TQ;@Q2HQA0fEO2Q!#MR~!#MRE!$8f2<qQ3[Q!0us%HO2SA!/8g-!#M`G!&4o-f!#MS'!&4`@5!%QJ2G!#76-!#MbO6_!#MbEP!$#fAQO4eg030oSAV!#:2$O2SAWO6!s$ag031PSAX!t:/!+-P%ZQ8pO3O4SAYeQAYg032WSAZQ6y!tj,5Q;NO3SA[!s[&8QQ!+/?1!+/Q'!+/~'!+0C+!sJ+!+1>&!+1k'!+20'!+2s'!+3K+!s\+!+48&!+4e'!+5&'!+5k+!sS+!+6P&!+6}'!+7B'!+7m+!+8i'v!se3!+:E&Q!+:r+!+;7'!+<#'!+<g'!+=:'!+>5%Q7Z!#>|&O3O3SA\O3!s$]SA]f0O4Q!w{+5Q;NQA]O4SA^eQA^g033eSA_!y~$=!+H2%8!3%b&dQ1eO!~V$`Q1h!+^{$!sO8i!sO+a!3AY,SAb!sX<l!sX+cQ1sO3SAd!sR<w!sR+eQ1yO3SAf!sR<{!sR+gQ1~O3SAh!sR;20!sR+iQ1g!{:$!u,%j!sY<1!sY+kQ2!w#$l!sR<5!sR+mQ2<O3SAn!sR<?!sR+oQ2BO3SAp!sR<E!sR+qQ2GO3SArQ4FO2SAsO2SAtO2SAuO2SAvO2SAwO2SAxO2SAyO2SAzO2p+05oQA_QAbQAz!%]L$A_QAdQAyp+05m!s4$fQAxp+05l!s4$hQAwp+05k!s4$jQAvp+05j!s4$lQAup+05i!s4$nQAtp+05h!s4$pQAsp+05g!s4$rQ4Fp+05fQ1e!$kg&!s$/!ui,A`Q1gQ!',e'8!',eb4!s@'!+NB-8yO!+NZ-!+Lr'!#8`&!sD+@!tH&Q>fQ!'-1-5!'-1IA{Q7aO2O!,UM,=Q!|9$Q;MQA{Q7[!sD4c!sD-~!sD4e!sD-!+Ea'wO1O2SA|!sT4g!sT,8I!sD4i!sD-B!sD4k!sD-8!sD4m!tV089!tz$SA}!sO4o!sO1J!sO&!uP5q!sO-!u@'4FO2!s$5SB0eQB0eg034@QA!y?&2xQ5aQ1Cg035HSB1O2SB2Q!0:I$B1Q1dQ7aO!x}$!s=0iQ7[!s=6lQ7~!s=6wQA|!s=6!v}$!s=420Q8B!s=61Q88!s=65QA}!s=6?QA!tX62EQ7!tX$yQB2!$%{8SB!s'$4eSB5QB4QA_Q2HQ3MQ2I!|X$1!1GXR!s%~!s%0!1GkHSB6O1SB7!sPE!s$?SB8O1SB9O2SB:O2SB!,g[$!$Y?'QO2SB!1d&$QQ!sM%=O2SB!+aa$HQ3}!vm$!#44%5nO2SB?O2SB@!sG']!sc$!#4G&!si%AO2SBB!t8/!#3\$2SBCQ2!#DJ&LQ!uY%DO2SBEO2SBF!tk1!+\F@6!uX$2SBGO1SBHO2SBIO2SBJQ2IQB!3I`&B!3^?$BKO2SBLO2SBM!t34!#5w06!s|%NO2SBO!sr$NQ!se%PO2SBQ!se0!$L}'!t\$SBRO2SBS!s\$R!uX$7O1SBTO2SBUO2SB!2$o0!%G-'!sd&WO2SBX!sd$W!tB&YO2SBZ!s\1M!tu-[Q2I!s8,Q!vk%\O2SB]!wh'YQ2I!u[,!wh%^O2SB_!#<M$B`O2SBaO2SBbO2SBcO2SBdO2SBeO2SBfO2SBgO2SBhO2SBiQA_Q3MQB:!$Cb;H!$Cb0!$OKa!$O%Z\Q!%p_/BjO7SBk!#o'K!+to'!vO%l!sn+m!$O3O!1Mu&4k!%oz$B!|Q$o!$OC$!t%%p!#P837f0!1R}%!vm6O4SBqQA_QB>QBh!s/$<QB=!#sV3!#]}&ACQ:;O2!#\l+SBr!$7{2!%,7%!&V/;wO4SBsf2!$7F-SBt!#]$C!&r}w!&rr$!$8''<9!$%C+BuQ4`O7SBv!xVI!%ux%!$_4'Bw!#t[Z!#W-$!}I$!&Cc$!1RS$Kf1f2O2SByO2f3O2SB!+;t&1Kf2!&Cg$B{!$T};!#tv+44p!28G&p+03kp+03l!1L51!|v~!|v>Y!|v0O7SB|!wCI=8Q5YQ!|h+!|eWf0!234&B}!wI$Kf1!vs&~!|l$!|i9I!vf'4L!$Q=1C0O4!|a$@QBgQA_Q3}QB?!#5@140!,&t'+03m!#5D~!#5DK!wL$!0H['!$~5-!#5>D!0BY'!wI[~O!&Lo$f!0H'$!w;9}!vS>O4SC1!w>$BQBf!w>$]QBA!#9X2!%ku04!w?~!w?/=yO7SC2!vp+!#8PV=}O2SC3Q!#8;:]!uP?O4SC!zT%FQBe!s/$CQBE!ugz!#6-A5Y!%a:-T!&{e-e!v6R!$44%0!&9c%!%q^6!$cU'7!#@s%8O1O2SC5!s:$p+05h!}x36!$TpD!#ra1?5!s+$!#z7$WO2SC7Q;XO3QAC!#r[&C!%Fn&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!$Tu~!$Tua!#Cn3IQ1Cf4O2SC9O4f8!sG&<wf8!&rs2?D!sE+!'G3$!$Tg-!#4%Y<I!#4+@:L!$FI39O!$FI,C:!%:MD!$SuD!$RLD!$Q1D!$OGD!$N+D!$LiD!$L<g@j!%J[$!$L1/C;!tJDl!#M`UDO!&r$'C<!#{3~!#{3%!#8Q>Hf8!$vN$!-G%$!$J6+7Q<!&i1&<T!&Lf-!$JH%@p!&L\+!&LR$?h!$J1%C=!sT'Y!%8X&?l!'3~&C>!$I}+!sC'p!$Is&C?Q<cQAQ!tR&9!tM$:|O2Q!%;/&BDO!%4Kb!#z#Uf0Q6^!$HMR8!#yk$7fw!$H442kp!%3R-3kp!$H9+!&Ky/!#HV%MQBd!s/$JQBLQ9CQBGO1SC@!#M\%BHO2SCAQ9FQ9GQ9IQ9LQ9MQ9OQ9QQ9TQ9WQ9XQ9YQ9ZQ9[Q9\Q9]Q9^Q9_Q9`Q9aQ9bQ9cQ9dQ9eQ9fQ9gQ9hQ9iQ9jQ9kQ9lQ9mQ9nQ9oQ9pQ9qQ9rQ9wQ9yQ9zQ9{Q9|Q9}Q9~Q!+bM,!z5?!z>,xQ!#?i%:!#?H%!%bG&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#?H~!#?Hh!#>f$yf;!%b|,;!$lu+!s=-SCC!+XH5!+Wb&:Ef6!#?Q0!#]J9!t'+B!t'/O4SCD!+X43!&kU$SCE!#@IF!+W8D!'JhD!+V6D!+QfD!+P2D!+NoD!+LuD!+KZD!+J?D!+I_[:eQ!'MU/!sdRiQ?]!sd]lQ:j!sdE!'-k~sQ:m!#Sd-u!#Ag6!#As{!%T_-M!#B,%B!$>:,B!'PSK!s%+?bQ!+A=$<f3!#B6'?p!$cI&@wf;!#AB$F!#A_&b!%Q9&?r!sB'G!sB&@|!sB+vf<!sB%!$?B&?y!+AS&:~!%Qg&CI!$?2/=f<O2SCJf<O2!sS'?|QCJ!sS%K!sS0>f=O2SCL!s,%M!sV';2QCL!sV%N!#f~%>O2SCOQ2HQ?b!'M~&;D!%Qe&<k!%Qe,@!sm$!'Mz,AO2SCP!#Xe+AO2!%Ql$!%Qi&@!sI%QO!%Q[~!%Q[&!#DZT!+>?4!'Mp>M!#Zn%N!+>9-n!+>9UN!#EC$M!#xp5!4Tm$2O1SCR!+>#,FfGp!+=z%!+=p;3Cp+04Ap!/O_&Jp!-|i%!+=p$;p+06>!%Q|/Q!s+$!+>/$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!&D<$c!s+$d!s+$e!s+$!2Fw$i!#^9;!#>k$:2QAD!#rl1!#=M8!#Ui+!#;q1!s6%C9!'I92!#<v+IQ1Cf3O2SCS!+np+!sf2;x!sf1SCT!#<kG!$MEC!+i?E!#c}9!%fA87O6SCUQ:g!#jpJ!+SY%!#RN$KO2SCV!#RQ'W!#7Nc!#R16:yQ1!%cj&2f3!&K6$4f5O2O3Q2Hf7!#3w%!s>$5f6O2SCX!+LQ,IQ1Jf3f4O2!u#$!~lX7f0Q3e!+I2%!$%J'!$&Y$CY!}Q6!/w>%SCZO1SC[!}T,!2ub&21p+040O!|k%!#Oz0QQBc!s/$OQBP!$ZU1!#:$8!{e+;\!#N+%\!#Gf&!s/\!$Z'G!|]A6QC9!#FC=6QCSO4!+w++!|I%u!#G%-f6Q;x!#_[H!$Z}~!$Z},!$Yo[E!}:;8O6SC!#CQ\!'pf<9O6SC^!'pf^!'qL]<LQ<J!#E8EJ!#D0?!#Czc!#C\T!#^g'4!%#W$C_f5!#@d'5!%$d$C`f4!#_</!'Gs$3O2SCaf3O2!'G/0`O2QCa!sW45!#hY$bf4!sW,=NQCb!#4g'P!tI%!$&M&AKO2!%'-$HQ?b!#E/$HQ:zf>!s0&x!+]r&2J!#`]&!#B:$9f:O2SCc!#B:]!#AhH!#AJ8!'g}'44!$Z7:!#_@&!$Z$/i!#_8'!#_3'3lp!06;&8p+04H!#_B5!#62-!xP6!#621!&EA%>!#ue-d!#5_&!s/\!#6=A!+5ZD!$h}~!$h}~!$h}X!$h^EN!#4vZs!#480!#@6&O!#Pl|!2[56!s%5AHQAJQAMQANQAOQAPQAQQARQ2LQCcQ=!+dk%=R!+fw$IQ1Jf:f!z]$e!#@Y<!~/s!$eN5f0QC5Q!$e:D!$$f%!~8GKp!17q&M!~G0!#jY$hOD!#A]5VQBb!s/$SQBU!3;&$!$+``!%i#-!#rRKT!#rR'!$2|UIf0!%i8'If1!st$!wf4!$+S-CYO2QCYp+05f!$/k4f!v,$ZQBa!s/$XQBY!$3%12I!$G{+!#F=%gQ2\O2QC!-?&%!$3:~!$3:+>g!$7%P!#K+'!w'U!&gw$!v|$K!v|<Q2JQCg!u};O4SC!$Dx$]QB`!s/$[QB\!$0WD1!%^I<=^O3SCi!%^I,C!+NE&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#p0~!#p0U!%]-D!%B:D!$-G~!$-G~!$-GX!%RrD!%RED!%Pw,:e!#@q6!%Pu~!%Pu;@oQ@rQ@sQ@vQ@xQ@{Q!%N6/HQ=RfCO2SCkQ:x!#@`a!#@fZ!%Mb+C5!$+;Z!$B^+f5!$+EO!#@o$E!#9f-!#LA$!#@t$_Q4FQA_Q3YQB^!$Ig2[!#B2-48!$Cq2l!#LwV;mQ!%7;+Cm!#3l&!s/\!#LwA!%6v~!%6v~!%6vz!#LwD!%65f!#32,Bm!#32~!#32%!#M#`!#32$CkQ2If;!$W^0!#3/~!#3/4!#LoQ!#3%2!#Lo[!#3'6O4!$|<9!$|>$!$j,&g036PSCn!$|@%9!$|@b5!s@&BI!s/'N!s/'R!s/'WQ!${t-6!${tICoQ7RO2SCp!#RM$Cp!xY$!#^?%!$lL&CnQCoQ7SO2SCq!sO&q!sO>TO2SCr!sO&rQ5n!sO;UO2SC!'-E%Cs!sx>WO2SCt!sO&t!$C<$!sO8XO2SCu!sO&uQBK!sO;\O2SCv!sO&v!sO>wO2SCw!sO&w!#Q3$!sO8xO2SCx!sO&x!sx=8>O2SCy!sO&y!uC=8OO2SCz!sO&z!v='!$}88O2SC{eQC{eg037TQCoQ!$}5$5TQ1CO2SC|Q5d!-3P%7RQB9O4SC}Q2xQ!s@0S!s@&~!s@4TQ5nO4SD0!s@4U!sZ%D1!s@4WQBDO4SD2!s@4XQBKO4SD3!s@4\!s@&4!s@4!wD$4SD5!s@4x!sZ&6!s@38>!tP&7!s@4O!u+&8Q2yQC|O1SD9!|@7O3SD:O2SD;eQD;!#=u$!s&$g038]!~B&:!~Bc6!s@'!$yX@!0nM'O!%/u<7!sD-!#v7'!s_$!s;'Y!s;7M!s8&!#3?FQD9O2SD<eSD=QD<QA_g039fSD>!%:[%9!v6&;!v6c7!v67C[!uu>8!uu-CY!s/'g!u]08!#5vID?Q5dg03:nSD@Q2vQ7fQ2{O4SDAO4SDBQ2HQ!uj-!sU$Q!sP&d!sP&CO4SDD!sP?b!sP&EO4SDF!sP?p!sP&GO4SDH!sP>82!sP&IO4SDJ!sP?:!sP&!|O$L!sP?E!sP&MO4SDN!sP?K!sP&OO4SDP!uH?!-X8&1|O3SDQQ4gO4SDRO4SDS!s^B!-Z:$TO3SDT!s^&UO4SDV!t>ET!-YP$DW!s^&XO4SDY!s^E|!%19&kO1O1SDZO3SD[!sk&\O4SD]!u'E!tK'^!s^&_O4SD`!%%/$DaO2SDbO2SDcO2SDdO2SDeO2SDfO2SDgO2SDhO2SDiO2SDjO2SDkO2QA_Q9NQ2LQ>E!'Ha$Dl!#a~a!']L,!$zME!'R0+D!$nHP!']l&Q>`O2SDn!#DW37!$ps46O3SDo!#N5/Dp!ueb!$pZ,!ue@!'UD$!'MW+Dq!uePC3!wk$_!wk&r!ue9]!ue5s!#E]1!#>i'!%dQ$D?!'|'$Dt!'U'$DuO2SDvQ!#{>$Dt!'UK$!tC%wO2eg03<4SDx!s_$fO2eQ2vp-0Q6f!zi&DAO3g03=9SDy!{2/6d!sG-SDzO4Q!sl%DzO2!-m20eQDBeSD{QA_QDDQDkQA_!u'&6!zw$|!v&$!&i\$SD}!zo~!zo69!#iSV!zl+1Jf1!'YN%SD~!x49!%3B'JO3SE!&NR-!#lRb!%2Q,!z>RBoQ!z3;M!t}0!%nl0E2!z19[O2SE3!'\O/QE3!z'-E4O2e!y8&7d!y~7CO3Q!yy;CO3SE5!yy+E5!yy6De!yv$FQDj!yv,1UO2SE6Q2LQ6]!tX&7!#mQ2!%39,!%2Uf!%1VQ!+Rm'E!#UPP!#a2,BxQ!%11+JQB{!+MD%!#Sy?!%1/5mp+03n!%1/o!%0>K9!#6M/!{2Q}!z0&B~Q6\!z0&!{B9!%0'+N!#`>1E9!{@9aO2SE:!vo&!{@':!t6,O2SE;!{@+bO2SE<!{C5E!{C>EO3SE=!{C,=!{C3SE>eQDF!{F%HQDi!{F-!1,F$`!-J`$E?!%xb$E@O2SEA!t|'?Q7o!}>+BQ9CQCZO1SE!,f~%QC!}t$D!$hv~!$hv@H!u8,E!uO'`O2SEF!-Lr+E?!{61SEG!$iW4Q!#]d'!zh4!$@Q-!$@W/!$_X&CSf3!$Im-!s4/!+L_;!s6-w!#[E$SEH!#}0C!s=:!#33D!'?I'=>O3SEI!%-i&!#4@A!t$G!$zW-!5tB&O3SEJ!t23:eO8SEKO8SEL!tGD!$#j8?YQ4~!$@'^!$Aj96O6SEMO7SE!#>A+?`O8O8SEO!#e'S!#de9!#>6'!+61%2Q9KQ:y!zT'P!s/%!#3Q'f3O2SEQ!+D>$HQEQ!$>k&!sk%3!&$[$!{A2R!#dU?!#d7+!$WA$!#d7-QE?f3p+04Mp+04aO8!#5;,!$U\~!$U\D!3zL$!$Ub&>nQ1`!'f`$ESQ!'ib'1`Q!'ib-!sI+T!'ib$!s6+U!'ib,EVQ>u!sA,W!'6M-QEU!#^t$EU!'iR0EXQ>y!s[,YQ!'iB-!s[%LQEU!'iB0EZQ>}!s[,[!'hh+ET!'i=-E\Q?1!sN,]!sN-UQ1`!sN,^QET!s='CQ>oQ>tQ>vQ>xQ>zQ>|Q>~Q?0Q?2Q!'ib1>nQ22!t+&_!v\,22!v\0!sI+`!'m@%!s6'a!v\/bQ>u!sA,c!v\1a!v\&a!v\2dQ>y!s[,e!v\1a!v\&a!v\2fQ>}!s[,g!v4-`!v\0hQ?1!sN,i!sN-aQ2!u0-jQE`!s=&!v2%6Q!sZ&k!v2,6Q!v20!sI+l!v2%!s6+m!v2/nQ>u!sA,o!v21m!v2&m!v22pQ>y!s[,q!v21m!v2&m!v22rQ>}!s[,s!ub-l!v20tQ?1!sN,u!sN-mQ6Q!sN,vQEl!s=&!v2%1x!sZ&w!|t-x!|t1!sI'x!|t&!s6'y!v2/z!|t$!sA'{!v21!#i;%Ey!v22|!|t$!s['}!v21y!v2&y!v22~!|t$!s[&F0!ub-x!v2/F1!|t$!sN'!'s-,EyQ1x!sN,3QEx!s='!y>%!'sb%F4!y>-!'vd0!sI+5!y>&!s6'6!v2-F7!y>$!sA'8!v20F6!v2%F6!v21F9!y>$!s[':!v20!s[%LQF6!v21F;!y>$!s['<!ub,F5!v20=!y>$!sN'>!sN-6Q6!'v:+F?QF5!s=&!v2&@!sZ&@!v2-@!v21!sI'A!v2&!s6'B!v2/C!v2$!sA'D!v21!$G3%FB!v22E!v2$!s['F!v21!-/a%FB!v22G!v2$!s['H!ub-A!v20I!v2$!sN'J!sN-BQ6@!sN,KQFA!s=&!|J&}!sZ&L!|J-}!|J1!sI'M!|J&!s6'N!v2/O!|J$!sA'P!v21!-q6%FN!v22Q!|J$!s['R!v21N!v2&N!v22S!|J$!s['T!ub-M!v20U!|J$!sN'V!sN-NQ1}!sN,WQFM!s='!'|R`!'r['@V!$Td+?7O3SFXO!'r5'FY!s^&!s/]!$-rA!'gB[!'fmD?HQ<MO7O8SF!'UpD!t3:!'dpIEIQ8uQ!'d>-F!$,pC!'_gD!']9f!'\dD!'\7~!'\7+!#J\:OQ<F!#KBD!$1^f!'Xh-!%F&D!4;h'7oO2!%F2$!#h++F\!$2>0SF]O8SF^!$2Py!'Wxi?bf;!#4I+_Q!'WX1TO2Q!'WD+Q!%E7$!,R:$@u!%E0&F`!%E0+!&ht%?n!%E0&Fa!sS$z!'T9$!,P_$?!s4%SFbQ!$e\$<O2SFcQ2HfDQ2Lf>!sE&dO!$fc&<!%F1$Uf=!%Xp$FeO!$e^&=O2SFf!#6v%!s6'gfH!sb+=!#YR,Fh!u@%!s+MSFi!sMD!$5?T!'SLC7!'24%7!/\Q$FjQAUQ2Ifc!#8]%kfc!$B$Q7!/Yj$71fdfhfip!29f&fp+03gp!-?/&Fp!1Q$&ep!0tm%6^p+06_p+06bOJ!zr$!#_y%i2r2r!-:w$ri2s2q!s2%si2t3H!-<p%ti2u3H!-=7%ui2v3H!-=V%vi2w3H!-=u%wi2x3H!-><%xi2y2r!s?%yi2z2q!s2%zi2{3H!->s%{i2|3H!-?:%|i2}3H!-?Y%}i2~3H!-?x%~i303H!u$%30i312r!t3$31i322q!s2%2i333H!-@v$33i343H2!u$$34i353H2!u$$35i363H2!t[$36i373H!}{%37i382r!tg$38i392q!s2%9i3:3H!~N%3:i3;3H2!u$$3;i3<3H2!u$$3<i3=3H2!u$$3=i3>3H1!u$%>i3?2r!sY%?i3@2q!s2%@i3A3H1!u$%Ai3B3H1!u$%Bi3C3H1!u$%Ci3D3H1!u$%Di3E3H1!u$%Ei3F2r!tM%Fi3G2q!s2%Gi3H3H1!u$%Hi3I3H1!tA%Ii3J3H1!sM%Ji3K3H1!u$%Ki3L2H!u#%Li3M2!-@[$3Mi3N2q!s2%Ni3O2H!t~%Oi3P2H!t}%Pi3Q2H!t|%Qi3R2H!t{%Ri3S2H!tz%!#XY$!x>%l!s+$m!s+$n!s+$!#yU$!4M}$q!#gI8nO2SFl!#Zg%!~v%QFl!~w,O2SFm!#gI'pO2SFn!#gI4G!#gI=GO3SFo!#gI'Fo!#gI3FpeQDH!#gI$JQDh!#va,[O2SFq!tf&6Z!#4_-rQECQ!#fx~!#fxB!#f?L!#e,~?M!#ck2EKO8SFs!s6,!#auw|O2SFtO2Q!#al'!#a0^6Zf4p!'bn%4`!#a0~!#a0Q!#a&'!#]vKE_QEbQEcQEdQEeQEfQEgQEhQEiQ!#[<1EkQEnQEoQEpQEqQErQEsQEtQEuQ!#XZ1EwQEzQE{QE|QE}QE~QF0QF1QF2Q!#Ux1F4QF7QF8QF9QF:QF;QF<QF=QF>Q!#S>1F@QFCQFDQFEQFFQFGQFHQFIQFJQ!#P\1FLQFOQFPQFQQFRQFSQFTQFUQFVQ!#Mzn!+Dw&CiQ!#Ml/u!#M6&!s/\!#Mlc!#M%D!+1HD!#L0qF]!#Gf~!#Gf^F_Q?gQC=QF`Q!#Fc$?r!#F6%vQ2LQ@!'tA%=OQ2HfCQ2Lf=!&`f%Q!&`>-G!#Fc+!#8F+!#E|R!#Es~!#Es46j!$B9%k!#Es$w!#Es%\!#Es%xf\!$`uRk!$Tr$jf]fafbp!2d{&_p!2^S%4?p!-^-&^p!1Dz%6Wp+06Xp+06[OI!xz$!$`o&B212y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#DQ$!#Dd$!#Dw$!#E2$!#E]$!#Ep$!#F'$!#F>$!#FQ$!-\7$3!t4$3;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!uB$3J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#Aac}O2SFy!#Aa1y!#Aa0z!#Aa&8!s5${!#Aa4I!#Aa=IO3SF|!#Aa+|!#Aa4}eQDJ!#Aa$LQDg!#Aa+2;O2SF~!tf&2:!#Aa,G0!#Aa~!#AaS!#8M&!$$t8!$#{%!s632QBs!%B'F!#B#\!$$-%\!$$-$G1!#B57G2!#ZYZLQ4`!st-!#}q$!$5GV>1Q!#}?-:y!-tj+!#By%!#}'3!#5C3!$=1+Q2:fE!#BS$!$5Q-!#BS~!#BSL!#B%L!#B}M!#BS~!#BS~!#BSx!#iO47!#iO$G3!#Ba+G4!s^&!s/]!#Ba8SG5!#Bdo!#B7:!#hgIG1!#hg2G!,pGC!+LHD!+H5D!#D#,!#dE&SG7!#C`~!#C`\!#d5,8!#d53?jQC>QC?Q!#aR6SG8!#B`~Q!#BL$!#BBh[p!'7x&_p+04>!#BGFJSG!#6;$!#BJ~!#BJ~!#BJ~!#BJP89O2SG:!#BJ0G:!#BJ/G!$EP'8:O2SG!$EP5K!#BJ=KO3SG!$EP+G!$EP4G>eQDL!#BJ$NQDf!$EP26j!$C>$G!$EP%G!/0m'QG!$EM,!#BZlH!tA'QD|!$DK+G!$DK1!#]e~!#]e~!#]e$!#Bd+:O3SGA!#Bd6!#]puD~!#]^hG?f<p!$?h~!$?hk6jQ6?O2!$/W,j!$/W0!sF%SGB!$/W%!s6'C!$+K+Q>u!sn,!$+E,GCO2Q2IQGC!$+E/Q>y!sU,!$+?,!sU%LQGC!$+?/Q>}!sU,!$'i&GB!$+9,Q?1!sH6CQ6j!sH+GB!s:&!#DSP!#`R~!#`R~!#`R~!#`R6!#CF~!#CFUA!#CF1!s]+!#B+~!#B+k6_!#B+0!#Af~f0Q!#|%$!#{whbp!35A&fp!#{wW!s+$!/7A$!$lT$!4@I$u!s+$v!s+$w!s+$!+Ju$!#B5~!#B5~!#B5~!#B5EDO2SGD!#B51D!#B5-!#B2'E!$hv6M!#B/=MO3SGE!#B/+E!$hv5N!#B+$PQ!$i#$!#]P%!'HH'Q2@!#Anv!#AFX~Q:1!#AL$!#AF~!#AFK?LO3SGF!#AF~!#AF,!#\='!7QF%GGO2SGH!#A[h2@f2p!#x;~!#x;b!#;sL!#?9~!#?9~!#?9f!#>g~!#>g~1CQGF!#>g~!#>g~!#Ym$|!#>g~!#>g0Q!#W{~!#W{~!#W{~!#W{XJO2SGI!#<l1I!#<l7K!#<l6O!#<l=OO3SGJ!#<l+J!#<l5P!#<l$SQDdQ!'AK$!%5E$2!/\}'GK!u-&!%9B$2SGLQ!5e1%3>=SG!'nP&9Q1y!'ZR$4gO3SGNO2SG!+TW&!${rW!-$`DDm!~2A@8!$|40!+SDG!-#k$DnQ2LQGG!u}&!|U/!-#V16O2SG!y1$!$|''GQQA_QGLQGN!uw&!ut4!#tr$!uy,!$~K?kQ4]Q?!0+`&!u9;QGL!+WH1GRg03?=SGS!wk,xQ1^Q!%7}~!%7}/!#@:$>FQ6cO3SGT!%$d\!%80$1JQ>!$m^$!%$d9Q!%7x0SG!/V+&5Pg03@LSGV!0h/'!14m$!25f+!#Ws$W!14r+GVQ3fQ2Lg03@fSGX!s`,!4OX,!0[F'!xSa5ZQ4]Q!14kDGW!xS'SGY!4Vf'GZQ!13f+xQ!13Q,1JQ1xQ8!}p$[!~0%\fAf1g03AHSG]!s[-gQ1<f1O2SG^O2SG_Q2IQG^QG[O2SG`O2Q2HQ!s<+!s~%!#Zj$O2SGaQ99QG_QG`!sJ3!0_-,6?O1SGbO2SGcO2Q9:QG_O1!0d4=9;!tP$^!,aC%!tg%dQG[QGc!0ax81JQ!0axC!sJ$!z]$!0ax31J!0ax8SGe!uB$x!0cO&xO2Q8|QGbQ9A!0a'$f0O4SGfQGaQ9C!%Pn2!3;U%SGgO1SGh!#8W%3fQ!s7%iO2SGj!$&l~!$&lJ!wP'!{23!,shDR!#L?T>FQ4!-Q$L{Q5YQG!0%m&O7SGk!#8pB!swAY!tL0SGl!tOG!+{f,SG!%HcH!,sk&!|y%>H!+E;$If1Q1JQ>H!#4#%n!|W%!6M<%!'D;%Gp!&zX$4u!sD%q!#CW4f0!}q&JO2SGr!#:;'fHO3SG!#5e-!#Ma~!#MaKi3T3Hx!#D:$T!|s&!1@\%O8!%fp,!%H4-!#?_$t!#<{%Q2HQ!#?l&Q!#?g-gQDuO1g03AoSGuQ1KQ1|!/iW%!#?~%!vc%ve!#Ak1DQO4SGw!#B>4R!#B>=RO3SGx!#B>+x!#s54yeQDS!#BA$VQDc!#BA%:!&0t$!#te+z!#7'&|!-@@$G{!uS6~!#B<-!v-$}!#B<^!&LW<BjO7SG~!|i`!+QO%!'MC'H0!#@qAv!#C0U!,v,$BnO2SH1!y'$!|n%!-Ck8!%HU+2SH!+od0H3QA_QG{QG|!#C6f?LQ4]Q=>!#=aC{!#C61H4Q!#C1-!1Gr$!%N{jH0!#BNHSH5!t=&>PQGH!#BA4SH6Q!%N50SH7!%N8l!#D~E@8!#D~$H8!#D~\B!,B$%QGG!#D~?!%Np1H9Q!#BJ/}!#BJ2}!#BJ$H!,Bu$H;p+05Df1Q!#BH+}!#@U$H<!#A\%H:O2SH=!#5-$!s<+!sr%!#B>'H>Q99QH<QH=!sJ3GbO2SH?!#B-$H<!#B-HGdQH:QH?!#A{_Ge!zc$}!#AJ&}!#AJ8H@QH>QGhQ!#@p~!#@p~!#@p]!#Q9$!#?J+HA!#?JFH8!#?J+HB!#70B!#@FI!,\&,HC!#@FU@:f1O2SHD!#@I'@!,Mj$SHE!zb%FQ2HQ!#@@'m!s;%G!#@@7Grp,1SfHO3SHH!|p-!#@1~!#@1Kp!#@&B!#Ze'E3!#@&$HIO2SHJ!#3Y%E3!#=^$HK!#@@-!#=k6gQHIO1Q!#@;%T!,5R%!#@;-HL!#@;3TO4SHM!#@;4U!#@;=UO3SHN!#@;'HN!#@;3HOeQDV!#@;$YQDb!#@;%EFQDlO2SH!15B&!%k,$2SHQ!uF56r!#@3,HRO2SHS!#[I~PQ={QDqO7SHT!#ZzL>1QDrO2SHU!zY/Q!#Zc1HVQA_QHQQHR!#Zcg!-?u$<!#>SBHQ!#>S2W!#>S/`!#>So={!#>SJX!#>S+>1!#>S6YQ!%mR1HZ!#\S~!#\S3=v!#>S%[!#>S/SH\!#\VY0!#>V+SH]!#\YDH^!#>Y0`!#>Y2`!#>Y%!%iU$H`fA!#>V/`!#>V%a!#>V&_O2SHb!#>V%a!#>2,`!#>V,cQ99QHaQHb!sJ3!#>V$d!#>V%a!#>VL_QHd!#>Vc`Q1`!#>V&`!#>V9eQHc!#>V~!#>V~!#>Va!#L_$!#XHOH[!#=W,!&Nj+!#W&W=w!#W&/=w!#=_%g!yk%hQ!#Vg6Q!#VK~!#VKXp!#=@KDt!#=&%iO2QDw!|d&Q!#=&8i!#=&'7c!+qR%SHj!#=,/k!#=,3WO4SHl!#=,4X!#=,=XO3SHm!#=,+m!#=,4neQDY!#=,$]QDa!#q]&x!#4U%!$6f'DZ!#s:'SH!7&I&1|!s>$SHp!u_52G!,Mz$!#=C$qO2SHr!#=C~PQ!#U\B!%=P1!u0%s!%=S1!#q|N!#Ug$1Jf!v=0!#>4?tQA_QHpQHq!#UalHs!#>4Cp!#>42u!#>4-!,Y;$!t^%H5QH6!#<Z3v!#<Z~!#<Z3@8!,9a$Hw!#r/eGGQ2WO!#r/JHx!#r/'Q!#r&-!/B>&!3$j&WO2SHy!#r&4Q!#q}9ZQ2W!5Vq&!sb$z!#r0h4|!xjDy!xj'SH{!#r0'H|!#?1+2F!#?112FQ@DO2SH}!~M%~!#?102F!#?1$I0!#?1&}O2SI1!#5K$!s<+!so%!,og$O2SI2Q99QI0QI1!sJ3!#>k-WO1SI3O2SI4!#?A$I0!#?AL}QI4!#?Ab2FQ2F!wq'FO2Q@DQI3Q!1T=M9@!x^&HzO<!#?w,I5QI2!#?w~!#?w~!#?wD!#VzIw!#?M+I6!#?M]!#V#0!|c$I7!z$%8!#?F~!#?F~!#?F9Gt!#4+%JQDt!#9a-!u~$p!#?K7Gt!#?K'DZ!#UO5I9!#?H3[O4SI:!#?H4\!#?H=\O3SI;!#?H'I;!#?H3I<eQD]!#?H$`!&e8%2HQ9JQD}O2SI=!#A`:23!#UD,I>O2SI?!#?#^!#n2,!#T}HH1Q!#Tr1!#lG1I@!#Tr%I>Q!#SN0!,[Z$!#<@%XQHY!#iI2IA!#iIl!#Q9QBoQ!#P~7!#hY1IB!#P~/22!#8s22!#P~$IC!yf%D!#hY322!#8v%E!#8<%ICO2SI!3>$%!s<+!sr%!#Q%'IGQ99QIEQIF!sJ3GbO2SIH!#8f%E!#8fKICQIH!#8fc2Q22!#8f&2!#Q%8IIQIG!#80~!#80~!#80,!#Of,!#fJQHhQ!#ei6Q!#e\~!#e\~QHKO2QE4!#O7@KO1Q!#O#0IJ!#6]3^O4SIK!#6]4_!#6]=_O3SIL!#6]+L!#6]4MeQD`e!&ho;O4O4g03BOSIN!t2/!&a\$!t5$O2SIOQDAQ2xQIOQDC!s/'E!s/'G!s/'I!s/'K!s/'M!s/'O!s/'R!s/'U!s/'X!s/'\!s/'_Q2yQIO!%&>-SIP!%&K3IQO4SIReQIRQ6!&c]$aQB1Q1CO2SISQ5TO2SITQITQ5aQ!s7$p-0f0!sM+p-0f1g03CXSIU!2>%%5dQ1=Q5TQ!,30'!&]J$A!&]Jb=Q!&]J5!&`Z4>!&`Z+SIVQ!&]f:>!sG%!&lO'P!se/SIX!s>'Y!s>1!&^8&!%Bt$>!&^/Hf1O2!1wf$f!1v%$3U1si3V1kn200112A00012113U13Vi3W1a!s?%3W!s?&2A12CpB013WSIZQ5d!wT%Q5d!wO%!&[5$O4Q1!{m$[!xw$T!sN7[Q1|!sN+!yG%TQ!sW+!s8+!s`6aQ1T!s`+]!sN=nQ1rO4!,8_+SI^!sS=V!s{/_!tT'_!tT?6X!sW+`!sN=}!tT4a!tT@!v3$ZO4SIb!tT'b!sW<89!t+4c!w9@!uZ,d!t+'d!t+=D!t+4e!sS=J!sS4f!tY?6_!tY+g!xc-yQITO1SIhO3SIiO3SIjO3SIkO3SIlO3SImO3SInO3SIoO3SIpO3SIqO3SIrO3SIsO3SItO3SIuO3SIvO3SIwO3SIxO3SIyO3SIzg03D]SI{!#3-%!$my+!/CC$^Q8|g03EhSI|!#>F%!#A7$!$5?&G!#:F$>SI!/'jI!#M^8>G!#M^@!$Km$!-:fR>IQ2LQGn!-:R>O:Q!#5|C<!#5|b8Q!#5|G9!&oXE9!&oX69!&oX69!&oX39!&lyIJ0!&_I$J1!1#r-O2SJ2eQ!s&&SJ3Q6!zh%ZQI\QIyQ!y\'p!,KM+!yW'GBSJ4QI}Q!y=a!,KQB!$4+$!,KQVLQHE!,KQC!yBAJ0!&[l$J5!0Bk-O2SJ6eQ!s&&SJ7!vT-[QIxQ!vf3wQ!sJ0]QIv!vx+!2bv%!/`,%!vx$H\SJ8!vx/p!$c0'!#q,l!,[xA:!/tT0O7SJ9!$@:_@[Q!&\#-!#zJG?Q6c!#iN$!#e#%[!,y/$J:!#i\K!#IL$!#PG/!y8$!74t%!81a$2SJ!+w+$LQByQ!&Z2$1TO2SJ!,fK'QJ<!#{/$1JQByf!sZ$=!#jE2!#JC$!#Q>$!'OK'1PO2!&]G-41O4SJ>!zCQaO2SJ?!,cG-O2SJ@eQ!s&&SJA!yw-^QIu!yw,!%;;$!#4p+9O2SJ!-St%J!#PI$K!sH$KQ3a!#fl&O2SJD!sR&EQJBO2!s@/FQE@!#gF'3f!#;['1SJGg03J6SJH!#9R%JGO2SJI!#m=f!#gQ$!6B1D!#iW,!u&+!#mO1JJQ>n!v23K!/:3+29Q2JO3SJLO1SJM!$lr&!sV'!%6n$29!v7%8{!sp3!&<6-J!&<6$!sG1PQ9S!#N[+J!&<<%JN!sE$!yk'SJ!&<<$!sa1RQ2I!tn&2SJ!sl%!s7$!sl%L!sl$!&<M-JTQ>}!sl3UQJL!uL&J!%7@-SJVQ?1!sT3W!sT-!5h5+!sZ,XQJB!sC'!&?k$!&^Y%JYQ!v\,`!vV,E?!&Rz'!sN%Z!vP/[!&Rz%!sA%\!vJ1!9Jw%JZ!vJ2]!&Rz%!s[%^Q!v90!#o^%JZ!v92_!&Rz%!s[%`!u],E?!v30a!&Rz%!sN%b!v,-Z!&Rz-JcQE?!s='!v#$!|S+d!v#,JD!yW-E!v#%!sN+e!v#/fQ>u!sA,g!v#1e!v#&e!v#2hQ>y!s[,i!v#1!&3+%Je!v#2jQ>}!s[,k!uW-E!v#0lQ?1!sN,m!sN-eQJD!sN,nQJE!s=&1!$zPQ!s%/!%XD2!/6S4!%t',!/68+!%XL$Jo!sf4!1-h,!s/&!/7V&!->0+gO3SJp!%YC$Jq!sw0!1/s&!s/,o!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!#Ae$!#OE6!s$~!s$~!s$YSJs!#D`+!&uj4!+7+$y!+7+/4!s2-2!sU6:Ff>!sI-!s22!sI%E!s=/SJtO!+8g5!sy/C!-Fm-!sy9B!sy1u!1:?4!s+%IQ1Cf>O2SJv!tv<!0EK+SJw!#OmCL!#NqT!,#B$!&vK'SJx!#OhB:!%+YA!1sK+1!515$Jy!#Jo$z!t82{O7O8SJ!'&f,!uMP!/=oVEJ!/=o2J}!$7TH!,:W%!%Cw$H!/;P$J~Q5Z!21a-!-J\$EJ!1%B$JzO3SK!0AT'8SK1!uaZ!w[E!xRC4!/Bn'2Q!wV&K!-G-HK2!w}0!u?%3!u?[}!$;bN:HQ=>!v~84{O3QK2O3SK4!v~-5!v~~!v~K1!+{e$2SK6!{P'K7Q:t!tp%8!vW~!vQ&!vL6YO3QK6O3SK!'>R+SK:!tZD!-NI\T!29%08O2!$@u$K;O3SK<Q4]Q!2>n'!swAJ~!sS$!%$:,K=!u/}!t~%JyO2SK>!-T5$K?!t|TK>!t|-@!t|w!tc&!26IH!w6%!tc0A!xj~!1Fe$WQ:\O3SKB!s-&C!vdUB!u#-D!vdxC!vdU!tc/E!tc}!wt+!xvG!tc0F!tcD!#3G?!28?$!1><'KG!su`!y%&QQ@j!#fc$K!0#+&SKH!t$`!/Fw%Q!su+!/U|D!#8%X5Y!-U,,KJ!'7I:BO6SKK!&l--!t=V?_Q4!0Vw-^O3SKL!xxH!s[%KL!#?y$!sl+?_!}M1p!#8\$5ZO3!,7%'O7SKMO8!s$5SKN!s,%OO!&KS~B!+oT'N!s+$Oi3X5__x14pB013X!#lH%B!%TKT!s%/9S!-,@%If>!#_40KPQJLQ!/EU'KQ!#cS&KQ@w!#h,+!#`_'f4O2SKRf?O2SKS!#^N'KT!#`J-!sD%UQ2If?!#_0$K!-xR'SKWQ!t4,Jf>!&0z$!t-+5O2SKXf@O2SKY!%VG'!t'%<mf!,3Z'SKZ!sn+f@!sf,6O2SK[fAO2SK\!sf+!+q]%|!+T<&;1!22t/;2!-04&?}!s?0?~!-0M,AQFeO2SK]f@!sb/9!1@8$!sI$!8/q%K^!22\0;=!sJ02Uf?!$L9$K_O2SK`!22S&!+W2-B!u:%a!s,%b!t31PO2QK!+Wf$!&p^$BO2Q!/Dl-!:5]'Q1Jf!-DD%Kc!u<%!s3%!&py'QKd!xW1!sN$!tQ%@!#o~-!s$%!vp%!s+YSKe!s51f!sV>!#sw0!+roX!220,3X!#tg$!s+$!&R=2O!$#U%!6OQ$2If!2s1%KgQ:yf2f9f!4@7+!&6zIP!&6z$Of3f:fAf7f8f>f?fEfFp!+r[8!6nG$Ep!5Lg%6<p+06=p+06@OQSKh!#vP-pB!%\4~!%\4C!#wvC!0@&6O2SKieQ!s&'!#wu+_QItQ!$1F8`!#~s$QI|!$&hd!/5hB!$xA$!$1#S7Q2LQHg!$1#YJ1!#{;1KjeQ!s&&SKk!vD1sQ!s80`QIr!$&F3!04N$8|Q!$&Al!$%Pg!$%%%!13|'XO2O3SKl!#=wNl!$%f'!$%Xc!$%G46XO2SKm!#5l+!'D9$Q!$%=@Q!$$xKJ?!/N|-O2SKneQ!s&&SKo!xF-aQIq!xF,JCQJFQ6[!$#v'JGQJHQJIQJJQJKQJOQJPQJQQJRQJTQJUQJVQJWQ!#zS4!3%o&Kp!#wR+!09>'29Q6Z!093'!sN%q!#wR,KrQ!09-$!sA%s!#wR/K!+2V%Kq!#?D1tQ!08v$!s[%u!#wR/!s[%L!s[$!#wR-KvQ!08f$!s[%w!#w&+6Z!#wR-KxQ!08a$!sN%y!sN,Kq!08a-KzQ6Z!s=&1CQJdQJfQJgQJhQJiQJjQJkQJlQJmQ!#w|j!#fM,!#c@D!#a;D!#^zD!#]'~!#]'0?!2kf%!#\j/!1J|+!#GT~!#GT6p!#GKmKPQKTQ!#Eu4|O2Q!#Ea,!#@B~!#@BFQ!#>H~!#>Ht}!#>H9|eQ!s&'!#5P+bQIp!#>H8!$zZ$@DQ!$Hc'@DO!8MH%QH!%x:$>!$BF~!$zC$!#>\R!$BF$I7!#>\]!/Q>+O2SK}eQ!s&&SK~!vX1oQ!s80cQIn!$;'1!$I>$9O2SL0!#I|$L1Q!$:~/Q!$:d,L!3I2%L3QL0!$:~/L4Q2;!#:-,g03KQSL5!#:3%>n!t7-6!#9b'!s;$!#9c'!sy$8{!sP-7!#9d,L8Q>u!sB-9!#9e/L7!#9e$L7!#9e0L:Q>y!s\-;!#9f/!s\%L!s\$!#9f-L<Q>}!s\-=!#9?+L0!#9g-L>Q?1!sO-?!sO-7p,1!#Rm+L@QL0!s>%Q!#<j%!vk'A!#<j,!#RU+Q2:!'`]'!sN%!'T,-LC!'`]%!sA%D!v'1!'T,%LB!v'2E!'`]%!s[%F!v&1!'T,%L!'T,1LG!'`]%!s[%H!uX,2:!v%0I!'`]%!sN%J!v$-B!'`]-LKQ2:!s=&!v#%!yl+L!v#,L!v#-L3!v#%!sN+M!v#/NQ>u!sA,O!v#1M!v#&M!v#2PQ>y!s[,Q!v#1!,F/%LM!v#2RQ>}!s[,S!uW-3!v#0TQ?1!sN,!$>u,LMQL!u0-VQL3!s=&1!#?A~!#?AP!#>Ua!#_?$K?!#xZ'!#xA-LW!#@E~!#@EMK>!#vJ'!#@E-L!'QhC!#ta~!#i9$>!tc$!#tH,L!,Xt+!#b_%LZ!#B1~!#B1~!#B1$!#b0,?n!#\W,!#at,L[!#BU2<!#aL$!#BU-!#`},>Q!#`i,!#\A1L\!s5/!s+2!#B}~!#B}~!#B}{!/^?7O2SL]eQ!s&'!#?9+dQIm!$^13!%%:$8|Q!$^+f!#ZBI\!#ZBZ!$^+\J5!#ZG1L^eQ!s&&SL_!vD1lQ!s80eQIk!#Bi+L1QL4QG@!#U#-!#Ar'L6QL8QL9QL:QL;QL<QL=QL>QL?Q!#?;4!&jT&!#<7'!&cq'29QG?!&cf'!#::$`!&cf3!sc$!#<1/`!#<1%`!#<1/!&cf%!t:%!#<'-`!#<'%`Q!&cf5!sU%!#;U&G!$P?-!&cf%!sH1L`!&cf/?!s:&1CQLLQLNQLOQLPQLQQLRQLSQLTQLUQ!#<F~!#<F]!#;B~!#;BS:!#;B3!sh+!#9S~!#9S~!#9S%!#9/66_!#9/0!#8_~!#8_~!#8_~!#8_=D!#8_9aeQ!s&'!#5/+fQIj!#5/22A!#5/d!3d+%!$^Z,}!#MA,@!'w<'!#5/$b!#5/0!sc'!#5//b!#5/%b!#5/3!t:+!#5/-b!#5/%b!#5/3!sU+!#M/'@!#5/1!sH4Lb!'v|,Q2@!s:'!#5/~!#5/~!#5/~!#5/N!#bj5!#5/~!#5/~!#5/F1|O2SLc!#52~!#52~!#52~!#52IJ!#529deQ!s&'!#52+gQIi!#Fk3!/CB$!#Fkj:!{OG>9!$x4+!/QSU!%sL$;!#tz$!#F~`!/4A,O2SLeeQ!s&'!$}d/hQJ7QAV!s8%O2SLf!/3XDO!/3\$LlSLg!#uN&0Q!%25%[QIzO3SLhO3SLieQLiQ4fQ4H!%2I$LjQLhO2Q1aQLjg03N2SLkQ1Ig03O9QD9Q2y!%=~%B1!u6$2xQB1!4Cv&!$w<$LlQ2yQB1O1O!3-,&1!-vK'!9>87!s5-6OO1SL!;5I,!s$3!sx7!;6E9!sm=!sk&2rQ!4NX'O3O3Q2yg03P<O1O5SLn!uJ$!s%~!s%68!uu$o!u-;!s$USLpQ4gQ2xQ2v!s/?2{!sA7yQ2v!v;%SLq!$^_'Lr!v^$?!xR$Q;P!xp$YO2SLs!s?6]O2SLt!s?6kO2SLu!s?6!1FM'Lv!sD6yO2SLw!s?580O2SLx!s?/!sf786O2SLy!sMD?O2SLz!sM=!s[8PO2!yh$!s<%O1SL{O!$bG<L|g03QASL}Q2oQB3QD:!%78%!z]$p!%87U9!s@'!%87@:!y3$!%87@:O!%875!s_$!s;'Y!s;7M!s8&!%879O2SL~QIQO5O7QLhO3SM0dQM0g03RMSM1p,2fxQ1IQLnQLpQLrQL|!v9&I!%HA$!v;]:!v;7Gi!uz>;!uz7;!uz7;!uz4;!uz<SM2Q75!%;4$Q2!70Z%6<Q2qg03SXSM3!{j$rO1SM!/-Y$!#6`$W!#6n'Ll!s='a!sF-YO1SM5!s7-ZO1SM6!s7-[O1SM7!s7-\O1SM8!s7-]O1SM9!s7-^O1SM:!s7&8!sQ'8P!sI'!4U{%!sW+7>!s40?!s40@!s40A!s40B!s40C!s4,~!tB'I!s/'B!sA'[!s/&A~!sa-I!sa+A|!s/'}!sF'|!sO-M!t@0N!s40O!s40P!s40QO1!#;$+!s$ISM;!sA;Q2xg03TaSM<g03UgSM=!,&N&^Q8P!/4K$M<Q!s=&!4\;$3VmSM>Q8?Q8BO2SM?!sM0!4WM%g03X5Q1|QM>Q86!/9|$2!sO3!4V3$hQ7y!sG%!t=2|!sE']!sE5!4`9'hQ7Y!sE+yQM<!%Vb/M@O3SMAQLoQ!,7~$!,:i'!,:X'!,:G'!,:6'!,9}'!,9l'!,9['!,9J'!,99'!,9$'D8Q!,9111WQBKO!,:>31!#S[%!sB8X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=85!t&97<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=%!,A4:!s$cSMBQ2xQD@Q7f!s/'d!s/'b!s/'p!s/&82!s/':!s/'E!s/'K!s/&DQ!s/'T!s/'W!s/'[!s/'^Q2yQD@!#3<0C!tk3Q!%dm'D@O2SMDQ!,7T$!t=%7f!vM%!s=3d!s=6E!sT9E!sT9:!s=<fO4SME!s@42!sW92!sW&F!s@3!4ji$!sW4!4l3$4SMG!s@7!sW7b!sW&H!s@7!sW$yQMDO1SMI!v{3!w,-MC!w0&ITQB1O2SMJQ5d!s4%QIg!#:2+!s=/f!4e2+!sB4e!sB>dQ8?!s=6c!sY>bQ86!s=6a!sY>`Q80!s=6_Q7y!s=6^!sp>]Q7k!s=6\Q7]!s=6[Q7Y!w=&J!#>k8SMK!s1&9SMLQA]!#T_%4fQ5ag03Y=SMMQ4H!/]Q$2SMNQ5dQ!s9,Q!s[$O4SMO!#Te$MNg03ZFSMP!#Gl+4g!#Go%!#K04M2O2SMQQIQO5SMRQ!/^c&8QMOO3dQ4hg03[GSMSQ16f0O1Q16f1O!8m+$aQ16f2O1f1f0!/e''6gf3f2O2!s/%!1oK$MT!#_J%!sI+!/':$!s/$0O2!sc&6f3O1f!4X#%1000SMUQMT!sB&4O1!t$$!sB&g03[e!54w%3f0n20!%q[&12!s-%0i3Y2b2pB013Yi3Z2b1!s2$ZpB012CSMVQ!uM4MUpB113Y!s+$ZpB1!sO$Wf0Q1<Q2pQ1gQ2oO1SMX!%z5&o!w>%!uM$!sK%!uO$Q1<QMXO2O3d!&7g%qSMYf6f5f4f3f2Q8rQLjQLh!s+$!#ZF&!%`~$?!%`~b;Q!#LX5!#Om4<!#OmE<!#Lq6<!#Lq6<!#Lq3<!%`~IMZf0O3i3[1l!wg$[SM[f1QLk!{%6MRO7f0O6ON!52v-g03\ISM\QMZg03]NSM]QMLO1SM^!zY$2HQ2uQ!%y>$!;hi$3^RSM_g03_ZQB3g03`bO2SM`QM^O2O2Q2{O3SMa!xI$!5/O,!7@G%SMb!#gA,0!tP%aeSMc!%x>%=QMZQMLO4!54`:!7B+%6!7B+$SMd!54c,!/ZI$!uA$biSMe!uA&fO2O1g03ckSMgQMZ!se$g03e2SMh!sJ&!6GJ+O!$gG%!51:$!56C/M\!z#&@!z#c<!z#I=!z#F=!z#7=!z#7=!z#4=!z#KjQ!y#0!xN5!60>%SMk!xN2Q!xI+>QMj!xI@!61v%6!61v$SMl!xI5jQ!x<%QMgQMj!s|&!x&9!5;EFA!t@&?!t@&m!5;H0!5;;7?Q1y!59g+IV!vf%2O!5:c2IW!s@/!5:C-IY!s@/!5:4-IX!s@0!59}3>!$kU$!sG&SMn!t@$vO!5Lq?6C!wb%!w_/SMo!{J,f0!{F3B!{Fc>!{FI?!{FF?!{F7?!{F7?!{F4?!{FKp!{FC!;%R%SMq!{F<@QMp!{F@!;'+%6!;'+$SMr!{F5p!{F/!sS&!{F4!wq0C!wqc?!wqI@!wqF@!wq7@!wq7@!wq4@!wqKsQM^f1!wq51b!#Am$!ww&E!ww't!ww<AQMs!ww@C!ww&A!ww&u!ww+1!ww's!ww/s!s|&!ww1!#47F!7D5%6!7D5$SMv!#47EC!#47/!x,BB!x,,SMw!tv$!#4b5!xA5B!sX%x!sX/!5H?7!t/$SMy!sO/!5H?7!sO&z!sO0!#5@3B!#5@$!sG&SM{!#5@G!7G$5SM|!#5@/!|G+E!|GcA!s@&Mw!s/'x!s/'z!s/'y!{J0B!{JK}QM^f3!{J86!{J-!;1Q%SM~!{J<D!ud&F!udcB!s@'!y~AC!#3,EC!#3,6C!#3,6C!#3,3C!vaJN0!~8@!;5w%6!;5w$SN1!|~+4!~8&N0!~8-N0!sS%!~84!we47!we-!8p=%SN2!we<E!we&G!wecC!weID!weFD!we7D!we7D!we4D!weK3!we@!8tc%6!8tc$SN4!we+5!we'3!we/3!sS%!we0!#6uF!7Jc%6!7Jc$SN5!#6uEG!#6uNF!w6,!tq$!#6rGF!sU3!#6o7!t%$!sL/!#6l7!sL5!#6i3F!sG0SN6!#6iGKf1O2SN7!#6l1N8!#6l/!|+29!|+$N7O3SN9!{{<H!{{&J!{{cF!{{IG!{{FG!{{7G!{{7G!{{4G!{{K:!{{@!;>y%6!;>y$SN;!zk+8!{{':!{{/:!sS%!{{2!w--I!w-&K!w-cG!w-IH!w-FH!w-7H!w-7H!w-4H!w-K<!w-@!8{4%6!8{4$SN=!w-+9!w-'<!w-/<!sS%!w--!#4%F!7N{%6!7N{$SN>!#4%EK!#4%NJ!w4,SN?!tr$!#4+G!$2a$N@!sX/!#4/7!t/$SNA!sO/!#427!sO&B!sO0!#453J!#45$!sG&SNC!#45G!7Qn5SND!#Cx0!{V'K!{V&M!{Vc!-?J&N!#MR&N@!s/'!#A]&NA!zY0J!zYKE!zY@!;EW%6!;EW$SNF!yK+<!zY&!uX%N!uXcJ!s@'!yzAK!~0FK!~07K!~07K!~04K!vUKG!}G/G!vA%!}G0!vn9!8}c%6!8}c$SNH!vn+=Q1g!$2i$NI!}C9M!}COL!}C/J!uQ%!}CGL!sX%K!sX/!}C8!t/$SNL!sO/!}C'g03f5SNMQ1|!}N0!sZ&N!sZ,!}P9L!}P%!s}&SNO!}P2SNP!&h\+!w/-!vm3!z]+O!z]cK!s@&N!zf'N!s8+!-Im&NL!y`0L!y`KQQM4O2O1SNR!yc$!vH$MQMA!ycD!6LL%6!6LL$SNS!ut+>Q!y[;N!y[=;I!#D3$L!y?HM!#Db&L!y<?M!#D<&L!#7V2!y4+!4Yw%!x}>M!si0SNT!x}2!#72$ef0O1QNPQMVQ!#rf'sQNI!#r^&r!#r^2s!#r^'NIO!#r^/NU!#Dq&c!sP$rQ!<e?%<!sm$dO3QNIO3SNVQ8rQ1=QNIQ1=!wn;!;O5%6!;O5$SNW!wn+@f0!wm9P!~JOOO!#Ij/N!x-HO!sU3!x-8O!x-'!sL&SNX!x16!~?+!sU/SNYO2O2SNZ!xC8O!s~-SN[O3SN\!xF2i3\1bpB013\f1Q2sf0O6!w&;!7`\%6!7`\$SN]!w&+?!#@l;O!w'=CR!v;%M!vjHN!vj'M!vj?N!v;'M!{r<!vg+!sR2!{~9N!su0SN^!v^2g03g=SN_Q;JQNZQ;J!v[;!9+t%6!9+t$SN`!v[+A!v[<Q!z`OP!z`1O!vtHP!sU3!vt8P!vH'!sL&SNaQ2G!#jy$!vP4P!sQ-SNbO3SNc!#3S3013[f0!wa'YO2SNdg03gYQNYO1SNe!zD2!~-/!vM0!|:%Nd!tY%!{J%f!wj5i9SNg!#I5C!6X@%6!6X@$SNh!#I5ER!wjOQ!wj1P!wjHQ!sU3!wj8Q!wj'P!{`3!{Z/!sL5!x-4Q!sG0SNi!#I%G!6[#5SNj!#I%&fAQA_!x?1!{f;!yq$!u06!zB3!x]$!yt$k!to?1bfC!#`L,!96>5SNl!#Wz$2|f;f1g03iSf1Q2zQ2zQ4hf0O5O2i3]2Hr!zv$]!uI$0SNmO4O4i3^3HmspB213^!s+,2qi3_4__rc!s:$_!s`$^i3`4Hinv!s4$`!+//$n211100001012!$1&%!t0$qi3a3Hf!tC%a!sSEb2HR!sR$b!sRC!wZ&!sL&0!sL-122000i3c1e!u-$ci3d5Hacc!uW%di3e4Hac!uK%ei3f4Hsok!s4$fi3g3Hfb!s3$gi3h3Hv!s3%hi3i5Hpin!sk%ii3j4Hsc!+E>$ji3k4Hsc!+$>$ki3l2Hz!u=$lf0O1Q37Q6wO1Q!1-J+!6-+'!0nL'!6+i'[Q1|!-Pr$NnO2SNoQ!0o12!6+D-pQ!sL%pQ!0or2!0p+'!5|6-f!sU&!0p7'!0pm&!0q#'!6%U1!sU%!s{'!6%:4!0r4'!6$J1!s^%!tR'!6$/4!6#f-4gQ!6#a$8BO4SNt!$9i'3SNuO3SNvO3SNwO3SNxO3SNyO3SNzO3SN{O3SN|O3SN}O3SN~O3SO0O3!0o{$!~X$O3O3SO4O3SO5O3SO6O3SO7O3SO8O3SO9O3SO:O3SO;Q!5{i:!2#v&0Q8sQ8zQ90Q!5x'-94Q98Q9BQ9DQ9E!'37~!'374sQ9tQ9uQ9v!+vRJ!s%D!&I3$!&Vq8!2k2,O<!sP3!2gs';mQ:8!sP-=!sP&!s/,<!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!&Vt~!&Vt~!&Vtp!&Vq=Juf4QJtO4f2Q:G!/gU;5!&Up+!&Tg,!5_}57!s~'v!1v02O!0-~~!0-~'!&S6V!%Xj$@j!&R/$!&SA1O!4`fC!00AE!/sbe!01,~!01,~!01,X!5R#[:i!0-Y0!sdRlQ!5LW0!tl:!00i~!zjBpQ!1q8/O?O7SO!&N<+:wO8SOAO8!s$E!%<]~!%<]?!#E^R;@!/z#+CbQ2JO3!&@V+OBQ2Lf?f4O2QAS!sL&1Jf6f9O2Q<oO!5Kq&;4!&>8,!&=m-?~!5Hl&;7!s?0!2[t$PO2SOC!sI+;fAO!&>,/DO!&=D&D!/n+$!&=x/Kb!sG02Uf@!'j`%!&=l&!&>H-!t5$SOD!s,%E!t&1PO2QO!/3&%IQ1P!4Y,&Ff!sJ&=Q1JfIfJ!sI$!5JD2IO2!5J,$!s7'HO2fN!t-+E!uW%Uf!'lO&Q;!1%[$IQ!5JA$Q2LfDfE!s{0Q1JfCfDO2SO!5J5%OF!'v22!s+~!s+4!%A~~!,#/+!5I|[;H!#n[1Q!5I[2fJp!5I]r!%Bu$!'ZE~!'ZEJ!,CF$g!s+$!'ZQ%!5F@';SeQ!5BR2O:!5BRE;UQ;VQ!5AZ<!#3^>!#DU$!#R>4=^Q;qO3SOG!#Qo'H!sS3!4:b+Y!#RA0I!#ET&I!sY4!3;W3!4;a+X!t@&JO3SOK!su-L!su'H!s~3!s/,H!sJOL!sJE!u$,=!',;5!tm%!to&!ss=L!ss3;gQ!581+OM!s`<!tL>;cQ;X!tL-SON!sd'!sv=!sA,L!sJFM!uHE!tC,!snY!t^F!uz,!'1T3;iQOJ!wH6H!u/F!yZ~!yZ3!t^~!t^X!#]2+4!vg,;q!ya-O!u#F!sJ>O!sJOL!sJE!u#5:=QOG!u#-P!sk=P!s/4!sJ~!sJ~!sJZ!#UL~!#UL~!#UL~!#UL%C9f2QCEO4SOQ!#UB99Q;!''T-@Yf9Q;yO4SORO4O4SOS!#TwB!#S:D!5<kD!/bXE!&'zC!/bzE!txE!/cD~!/cDo!369[<H!2@|$OT!#QkZeQ<MO7SO!,s,D!#W$C!5/5O!#RGF!#REu!%g^U!#QM$K!%-|%!#Qy1V!#Q#+1Q<W!2C@+@pf1!#P3&@tQ?i!#Qk+nf!3-=+3Q<_!0?D$!sQ&y!sc$w!2B3%!sY'u!0AC/<dO2!2B,%Q!3/Y'7!04i$!3/A&;!;i/$SOWQ@0Q@1Q!3-n$;D!0\/&Ff!0\/&@3!0\/&CQQ2Uf!+@e%OXO2Q!0\%$;EQ2L!#P>$O2SOYQ!5s@~!5s@o!&gp2!5&HJ!#OU%!2C9+T!s5&!#PC'!2CBF!5&TVN!{J$!%gR&!#Mz$<seQ!5%3/NoQO9!%j5+1!#M=H:>Q:9O3SOZ!#?n%[!#<h&!s/~!s/~!s/~!#?nh!#=^<!#=7%X!'A7'!/:G;@Y!0tK2!#=Ze!5#QC!4~$D!4|eD!4{'D!4yhD!4xJ~!4xJN!#e~,!'/ZV!4Yg1?LO3SO!4A['!4vM:!#;HrQ!#31=!#:h'=Ef9O2Q@q!#9t'=C!2Vd,!4uQ-C_!s?'=K!0TH7:O2SO]!s,%!2Vd'@wQO!5@A45f;O2SO_!s,%`!2V@/:|O2QO_!sZ46f<O2SO!2W?$Ob!4xI'RQO!#ew$<h!sj'!tw$FeO2SOcQ!-mn$A0!0s<$=O2SOdO2SOe!t+0;!1Ta$Of!4qf$OgQLc!tc-!4u8&Of!/?4%SOh!#dki!#;3U!,P8,!#c]-!20I7!#:z1!#;H'!2W4Ue!0JA0!yG'XQ!4tk$1|O2SOiO2Q!4t]6No!4t]2O8!#:rS=^QOZ!#S_'j!sE3;dQ:9!sE+k!#80&!s/+j!s/4!sJ>k!s/~!s/W!u&G!sJA!#;,w!#QU-!#:k6;y!#:fj!4rXD!4q=D!4pLD!4o[D!4njD!4mO~!4mON!#:f,!4lH8!#9j~!#9j<o!4l,&=m!2hm$!#Lg&k!#MB/3`O2SOl!sI,!3WK$=p!#MW+2LQO^!#MD&C`!#9a0O`!3V</!#9N4O!1+J+z!#9;,!#9&$!#8n'Og!#8Q$!4l$%!#8F~!#8FE!#tt0!#8AG!#Ll,!#8Fh=teQ!4k@2O7Q!4b--NpQO6Q!4b%;1}!3LJ0!4Y8I@9!&6cD@!vn%!2Y|8Om!2Yy->BQOiO2Q!4[n6Np!4[n2O5Q!4Vk1O4Q!4Mm1O3!2Vl/NqQ!&uh'!#:n%!'1aS!4Ktg!#ET+!4KGS!4K-'>_QFtO2Q!4JY8Q!4JC:!w$%!4J85N!4_p1zQO1Q!4C/1O0!4C/E>kQ>lQ!4B[,!,{qM!#y{,Q!#4j=!x'&xQ!#Sg/!4>+$GO!$L},!-W1-On!sX:HO2SOo!s['!'}\&?9O3SO!55w'bQ!4:F$!st+q!#=`&!s/+n!s/4!sJ~!sJ~!sJh!w'+!vx+!vj+!#w:+d!-wU%!vu-r!sfO!+'J'XQ!4Bu&!sq-s!u7=!sA+r!u7W=^Q!4EQ0O!62Q&!s/,!tB5!sJ~!sJ3!v[?!#{`4!6B&3!2cF+!5>^,!s/&^!4>]?O!-|&&!wCb!sA,!snGu!sJ=!w_~!w_W!uNQ!v>>!#4+~!#4+~!#4+{!#zZ~!#zZ~!#zZ~!#zZ&D!#zZ%!3G^-!/wf'C!1Xg'!#P>&8Q:E!$PJ&SOv!#AHB!4;HD!/-`E!$PM[:p!'wV$!$PM2w!tAD!-kDD!47KC!/0gE!-l0N!sH:!/V;~!/V;p!#|9[?Y!1Zv^<L!1ZvG!2q2~\!&]?A{Q4]!6xC,OxO7SOy!t<+!40MH!$PJ~!s+$!$P8Q!-`G$!3>I$!&^~$!&lv'!-?\-;Q!404&?e!#gT$z!&+z'O{!$Po&a!#}t2|QCFQCGQCHQCIQCKQCNQ2LQK]!#|U'K^!#|`+!/WF$Q!6r%'4oQO!$MU%C!/81&2HQ;A!#|]$HQ;BfKO2Q;CQ;DQOY!$Ms0!'CB$O}O!$Mt$}!$Mt~!$Mt~!$Mt&!$Mb1!4+&W!#Wm%!4+40f9p!4+6r!,Hw/!s+$!&iSH!#}D$@6eQ!4&V2N~Q!3~#-NrQN}!3~#<!#X[2@<Q!#WN0@>!#SL$!3}t6Nr!3}t2N|Q!3|91N{!3|92NzQ!3tr1NyQ!3q:-NsQNx!3q:7!t|+!3q:+!t|2K!t|&!3q/5Ns!3q/2NwQ!3k<1Nv!3k<2Nu!3k<Z@SQ@TQ!3j?:!#3q>!#Co$!$LC/!6`?'O~!#D6&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!#JT~!#JTL!#I+'!12cD!#GO9@\O6SP0!#@LB!13#~!13#~!13#~!13#A!3]a]A4O7SP!'h%+!3]a~!3]a-!#6F>@o!#B@+P2!13m>!3Zs$!$'-&;O2!342~!342H!$&G:!33sF!#q:'!3ZU\!1#q0!#?U$A2eQ!3Y?/!%;B+Q!'xec!~/E!3XP,!~x:A6O!3X<[P2QA7QA8!yI+!x0@7Q!3WZ137QA:O1!#?[3tO4eQ!35zRQ!35c9O;O3O4SP3eQP3Q!35^$!35N'NtQ!%@:2!34U3!%@p+!34UE!%A}+!34U<!%Bx+!34U<!%Cs+!34U3NoQ!347NSP4!33}5P4O4SP5eQP5Q!2zi'B;QBiQ!2lW?!#O]2!#;p$:2Q=_!$c|%!#;x&SP6!#\[2!6ox:4QC9O4SP7!0U@0SP8!$,[C!#ZdC!0-O[BuQEMO7SP9!sgZCUQOxO7SP!+Q`+Bw!#7w_!#T+=!$Q}&!5pQ%!#S//P;!$z6%4O2SP<!#R^+!sV$5O2!1jH$SP=!2Kh%L!1xY$SP>O2SP?!#RU&Kf4!$;{$P@!#RH?!#7^<!#Pt+2!3ci&7O2SPA!0cx%!#7'%!18&&!$%6$5p!17b/hO:!#3K/!2j\0!2fP-!2cF7!2`9,!$t4P!2`?$C7Q=^O3Q=!#J{'P!2AL&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#J{~!#J{~!#J{2!#kLE4{!+Nx$!#kL0!#6XY<JQ!2_]~!2_]~!2_]|!2^}P!w6QMQGl!w6-!2_-8O!$fR~8!$fIM1f0!#;J2Q2Hf:Q2If4!2_a&?jQ?mQ?qQ?sQ?wQ?{QF!6jJ&;f9!3YZ%!/x?$fEQ2Lf;f!7Zt&f<!2^Wf!#;xH!$d-Gf0QPA!2^rX!#<`1f5!2^~Q!#=$$!3YZ0!2_'6C@Q!2^p~!2^pU!ya@!s%'!#7R$!#b4+bQ!8@M+P!sE'!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#>7~!#>7U!#NR/!s+-:Af<!,'T,!2^O'B!s=/!%V`$!87i<<!s\'E!s\2!87_4!$V9J!%VNf!%UUg!2^p~!2^p~!2^pq!$&:F!7~wD!7}hD!$Xqq!2]tD!%SR~!%SR,!'h}]:xQ:yQ!%S2$>f4!$YQ+v!2?f$LQ<ef=!$Yj-z!2]>+!s?0;0!2]&+!7wM/CM!%Sf+!2\k%!sY'6!s@'K]!7vk0;9!s@'OC!+jf&!#W&$@!$&;$:x!5/v'B!$&O&@3!7'c$LQ1J!+i/%OXO2Q<kQ2HQ<nQ2L!7t[$O2Q<p!#B]m!s+A!$&=fN!#C5-!s+$P!%Q,+!2\pY!&7_1Q!2\^2fKp!2\`h!$&N-!/Rc~!/RcL!#Z`C!#<Y$:2Q=`!#bu1!$}KB!%if2;u!8Kt0!$@s-x!%jD;;{!s\3!$j/f!2\y}C^!2\^1!sdP<IQO?!#P/-W!#6@s!#OmEOV!#c0$!#cB$D!$8n+3f6O2Q1Jf7f8!&6Q$Hf:!#3n%3Q1Jf8!$hB%!%_B'f<Q2Lf6!30C%2IQCXQ!2CdG!#33N!#N|/!2]`'CY!#NR1Q!2]A-f5!2]C1!#N?$!+i80!2]HG!#9X>!|M+;q!#LZ%!47x&!s/]!#Fr8!}EK!3=b,;}!%/Kg!%E]D!2]0~!2]0E!2[-F!%C`D!%CAf!7K-[?]!~v1!#BP:!#BDo!#B+0B012ki3m4__p!sv$3m!{lKOVQ!7I_'AL!%CA+!47a%!s@&<Y!s@'?k!0us%!#@y%8O2!#pz+<`O2!$t+$HQFf!#BI$!%kx&7O!,-;%!s7'>O2SPFfC!3<9%HfFQO!,'s%!$Dn$;f<O2SPG!$tI~!$tI?!#@Y/!s+$kpB113m!#4|%!2\JD!#5:0!#]#+!%Ax'5p!2\[N!#5^$!-ER-:!$&>2!#5A@!#[$%m!#r9-!%\S&!s/]!#5LA!%Syg!#4x~!#4x+!4G%~!4G%eJ!4G%$P!#UqC!%Q>D!#P1,!2],8!#i^y!zgA!%&,$=nQ@qO2SPJQ<\!0ba%1Jf4Q=JO!4Dk%PKQFvQFbQ!1&;$AQFdO2SPLQ2LQCeQFeO2QOeQ2IQPGQ!2]Ie!#3IZ!2Cg+!27[F!#35W!2]XBE!#Am5VQBbQ!2ZT-!2Vd<Q!#3^Mi!$Jn,P!%m@&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#~q~!#~qw!$JR~!$JR~!$JR~!$JRb!$Ii,!2VS~!2VS+!#5?>!$I[@2HQ=R!#|,$!%<s$!2VN~!2VN@!$IRT!2VEi!%;S/p!2VE;Cl!#F/WdQ=!8GT'P!&$P&!s/]!#TUM!#TJ&!$xJ6!%sY$!$B]e!#F[~!#F[~!#F[W!#F<D!$sif!$ru,!2Vf:!#F`~!#F`;P;Q!#FU'!#FC-PL!%H1+!$0L$9!$0L~!$0LL!#F9I!$0:9!#F9^!#3`%!51^0!2Vz=!2O`%Q!2Ki%!2Hb&Q!2Ew?Nn!2C'$POO4SP!2C'$!2ES$!/o~$!2Dc$LQDeO2SPQO2SPRO2SPSO2SPTO2Q!28%$PPQPTQA_Q:0QD}QH7Q!234&HJQ!22^-Nn!02x5P!02x=POO3SPU!-pC'PU!02x4P!02x%FQPSQA_QE6Q!22H,!zP3!$Q&,!$PK~!$PK+!$P+D!$Oe,E!}Ta!#ja<P;QP<QP=Q!$Nk+JQP@Q!2357!|II!$Ni59O2!$Nf0:!{p%9!$Nf$7p!23q'p+05j!$Nf1E9O4QE;eQE<eQ!2/`0PR!xH$AQEB!0Mp~!0MpEEEQ!2->6!#5O5!$`;3!#iv-T!4EL-!2,{C5!3H`%O4SPV!zsC!2'cD!{=E!%02<CU!%02^!3GW]C^QOx!sd-!1,Z$O8O8SPW!#:l_!$&{H!#ep'4!|C&!0P]+OVQ!3CW$7!$%1%z!#gW$Hf;Q2L!3R<$!#fZ-5Q!1-d7!s++SPX!#:YK!,ia3!}B'P!3]W'!#:]-!}N&!'/@&QE?f3f!;s{$p+04ap+06AO=!}N-!0lh~!0lhRESQEVQEWQEXQEYQEZQE[QE\QE]Q!2&p[!0jL~!0jL~!0jLqQ!{U2!s%5!#K]1!-V35cO3SPYQ!6iq$!#Kv%Z!#K@&!s/\!#k#B!%DLC!#H7:!1rtGOO7O8SP!#HcC!1q{D!%D>E!1rE~!1rE~!1rEn?]!1rE~!1rE/!#M=,!1q]3P\O8SP!1Pu,!%A0~!%A0^f<!#9?&SP^!%A'2TO2Q!%@y+QO|Q?q!#Z_%2LQ:!6FH%OWQ!3s?$!s4$CO!#z-$2Lf@!%@E'LQ1Jf>f<O2QK_O2QK!?i?$K!$?<$?!sK/!1Qe\SP_!sSJ!$<`f!#F>+!0sO\!#<=$!0sY1fop!1pTYK!yg$!%?^-!0s[~!0s[~!0s[~!0s[\FmeQFneQ!1k:0PQQA_QFqQ!1jt~!1jtX!#JuE!#J/D!1j+,!#GP~!#GP7|!#GP0!#FWfOO2SP`!#FZ<!'S|&Q6Zf4fM!%IW&4`p+06@!#FZ~!#FZQ!14>'!#F&~!#F&~!#F&~!#F&o!%mv'Jp!#Et0!8'@&!s/]!#Etc!#E1D!%cBD!#E1~!#E17P\!#AO~!#AO`P^QO{!#@y3!6`-$Q<gQ<h!$qh$!8\>$!&2%$f;O2Q;:O2QPFQ2HQFgQ2Lf=!$X4%!22=T!#@O~!#@O9!1O`X!#62%!1Oj0fhp!1k0T!15#4!#?x~!#?x~!#?x~!#?x3zeQF{eQ!1iQ1!s/$F~Q!1i3~!1i3U!}63!#ci9!8856P7!#x}F!1h0D!#5ADE!$=UC!#k7,!#a|+!#k7q!#A;'3!#ae9PDf6O2!#kV-f4!#aNA!#3>?!$V&,`!1iU'!#AG02:fE!#AG$!#AB%!#kF-!#AB~!#ABL!1ik~!1ik~!1ik~!1ik?Q1!#;VB!#`F:PY!2,@/P!8D,&!s/]!#AB~!#AB%!1haD!%|eg!%{yN!#[k~!#[kb!#[X19!#[X6CF!%4P%!#Yt~!#YtA!#@Ks!1i9V!#Yt4!#@P~!#@P~!#@P~!#@P2G;eQG<eQ!1gW-!16c&GKQGOQ!13&-GRQ!11Y6GU!0#G%!1'x$Q!1$&$!/|'~!/|'O!#A-I!$hi,!#}q,CSO4SPc!#A1C!$C}C!$[/D!#jq9EMQO?O7SP!%'H+GmO8O8SPe!#A/[!v12GoQO|Q2Hf6Q!%U'$!2Y2$L!4NB$SPg!%AR$Ol!#@o2SPh!#@lF!#[H-RO2SPi!~\&S!~\%RQ!1#6/fPp+06CO8SPj!uE$!#@s~!#@sQpB!0#T;GveQGweQ!0|}6GzQG}Q!0xO-!0w'6H7Q!0rW'!0r1+!0o>~!0o>U!|^C!|<EHB!|<e!{u-HC!{u%k!{ukHFQO|Q!{k%!{b'=C!{b5l!{bJ!{U7p,1S!{P0!#7M$!{P~!{PnHLeQHMeQ!0l:6HPQHSQ!0iL-!0h$6HZQ!0cN'!0c$%!0`5~!0`5U!{Mf!$W:+!#7QlHhQ!#6rHQ!#6:~!#6:sHkeQHleQ!0\u6HoQHrQ!0Y$-!0W\6HvQHxQ!0R,$!0Q_%!0M~~!0M~U!yhe!0M>,!yhmI8!yh~!yh~!yhBI9eQI:eQ!0K=6I=QI?Q!0I+BIAQ!0Fz'!0FT+!0Ca~!0CaU!#4Upk!#4Un!#;eGQ!#;?~!#;?sIJeQIKeQ!0BKBQ!0BB3!0B7-P!0AY'!0B7?!0A>0SPnO4SPoeQP!-yA-[Q!05q+!-&k&!s83!0;I&!0:}'!0:^4!0:?'!09s'!09T4!090'!08i-IhO3SPpO3SPqO3SPrO3SPsO3SPtO3SPuO3SPvO3SPwO3SPxO3SPyO3SPzO3SP{O3SP|O3SP}!0+a2P|!0+a0[QP{!sJ4z!0,,2PyQ!/~F1Px!-|W2E!-NV/!-|WUJYQJ[QJ\QJ]QJ^QJ_QJ`QJaQJbQ!/uU1!-z$W!|V0!s%D!#aW2!&j}6!/qz0P~!s[3!84k5b!$Cf2:6O3!/sf3Q0!sq&!s/+!t'+!s/+!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ,!%%W~!%%WL!s$~!s$HSQ!#cE8!s+/:A!%Vb-!/rmCJvf?!sI-!s22!sx%C!s=/O!/rjAF!81-/!sv/!+DC'E!sv1!/rg=?O2!tm<!%m/+SQ2!$UeY!/r7EtQ!/qJ%Q!'W@C!/75f!/ku}K7QKK!uA%!'Y9C!/i~D!&v9]L!/^7$!&1kP!/iWD!/g{D!/f`D!/e%D!/cfD!/bKD!/avD!/a>D!/`i[KJ!wkA@jQ4]Q!;'G'!$Z4,!/^N8O8SQ5!s,%6!#|?~!#|?,!+DZ/i3n5__x1!t'$3!;Z4$!+DiZ!/^P'@Q!/]/,Q7!-{30r!/Xd1Rf@O2SQ8!&sd'Q!/4D&<mQKg!sn,:!-[?/?!/]w'KXfAO2SQ;!#}y'!se%CPfE!sd,<!-{n+A!s\$[fBO2SQ=!s\+!t%%<`!&4T1!%W8$K]!+F6,!+Ek-OC!/\1&K^!+F+0>!s?+`fB!s?-K!5Ox%LQ1JfE!+FE$!+Eu/OE!sG0<l!+Eb+!sG%!'^l$DfCO2SQ!t5$!sx1PO2QQ!$Bg$!%Y+$D!&v24KdQ@!'u8'Q@5!w\2d!+GK'AO!/]Bo!wV'?!s51@!sV>!$&[f!+E@33n!#YA$!s+$8f0Q!/]&`!$9/1!/]44fMp!/]6TRSQA!~Z$!$'%,!-b$~!-b$C!/\X:Pw!/Y:0_QPv!/YL2PuQ!/T>1Pt!/T>sKpQKrQKsQKtQKuQKvQKwQKxQKyQ!/QgfQ1!#5dN!#EG,!#BCD!#AX~!#AX,!'t6+!#9g~!#9g<p!#9^gQ7QQ9Q!#8a4|O2Q!#8W,!#3]~!#3]FQ!}u~!}uX!/P,9Ps!/LS0bQPr!/Le2Pq!-zq3!/Ks-!-zqVLAQLCQLDQLEQLFQLGQLHQLIQLJQ!/F`1!-x`WQ!yiQ!}cq!-x`f!/B%D!#KRD!/A0,!#E?$!~S~!~S~!~S&!#Dx-<b!#@B,!#Dn+!~t3=!#DW$!~t/!#D:,?Q!#D0,!#?{0!#3A~!#3A~!#3Ax!/@I:PpQ!/==2hQL_Q!-u5BQ!-u$7P}O3SQBO3SQCeQQCQ4fQLjQQB!-tx&!-?12!-oQ4!-oE$SQDQ2!-lR,!-o6/!-o'0!-nx0!-m21!-n]/!-nR>!-nG>LzQ!-mU8SQE!-I@/L~QPnO5O7Q!uz%FdQQFQ!-jj3QDQQE!sY&Pnp!-9j$!-hX:QM3Q!-hKK!-hC'!-h;'!-h3'!-h''!-g{'!-gs5?!sA'?Q!-dV=M@QLoQ!-WH4NnQ!-WHF!-VO0Q2!-T}3NnO!-SY&!-U'7!sF/!-Tr6!sF/!-Ta6!sF/H!sF4b!sF%!-TH6QMCQMKO9SQGQP4!{f&4fQ!-Or3!sF$O4SQH!-Or&Q!-Om1!xr%!yS/MQ!yS$SQIQ!-Ob+QH!-Ob$Q!-Kx5QBQ!-Hl6!t$%QI!-Hl6QM\QMZQM]QQGO1SQJ!-Hb7QM_QM`QQ!+p'$2{O3SQKQ!-H73Q!-H20QG!,^H1!-Gp7QMe!tJ&L!,eu&!-Gf%QMh!s@&!>74+!#Qf&!-Ga8MjQ!u80QKQ!-D\B!ts5!-DB7!tk-!-DB%!tc:!,r7;!-D$2Mn!,K$&!-A_:Mp!uD5!->ZA!uD5!->@7!uD-p!sb%!uD4!tR'sQQJ!-;R,QKQ!-;5B!tR5!-:s7!tR-!-:s%!tR2!vh=!-:Y1M{!vh+!-7/3M}QQJ!-5>,QKQ!-4y?N0!u65!-1q8!u6,!-1q&!u64!t@'!-1T?N3!t@6!--L7!t@-!--L%!t@0!vN<!--22N6!vN'!-&i4QKQ!-&U?N:!t|6!-#M7!t|-!-#M%!t|2!-#M/N<!s~6!,|E7!s~-!,|E%!s~-!uz=!,|'1NC!uz+!,xY;NE!tb6!,vN4NG!tb/!,s`%!tb0!sf/!,oW-NIQN!,d,$O4SQN!,p0D!,n/1@!t2:!,mm1N!B4-$!,k=0QNQNUQ!,j,=!,ik1N\!sk+!,f]<!,fC2N^!w++!,cZ9!,ZX2Nc!t5/[f0QNdQ!,`OCNf!t6+!,_~9!,_d2Ni!sX+!,\FMNk!s\+lf0Q!,ZS$pB!,ZL2!s2$!,ZD%p!,Z<Gp!,Z5Gp!,Z/g!tl$!,Yk$d!s+$!,Z<$f!s+$g!s+$h!s+$!$=Y$j!s+$ki3o3Hn!,YC$of0O1n10213\12001021113c1112!$ep$!$>~$0!--dF!?2h%6!?2h;61p+060p+05!?2hA6!?2h?ei3p3Z!;Jx$3pi3q3Z!#S%$3qi3r3Z!$i1%ri3s3C!41[%si3t3C!s@&ti3u3C!sg&ui3v3MZm!s3$vi3w2T!sY%wi3x3_H9!vH$xi3y4HGRm!s4$yi3z3_H8!s3$z!wh7!x6/i3{3_H7!sS${!sSE|3_H6!sS$|!sSE}3_H!#s$$}!sSC!sF+0!ss;~3_H!}f%~!sSD403_H3pB0140!sSE13_H!x-$41!sSE23_H1!sS$2!uwD433_H!s3$43!sSE42_H!sR$4!sR?!~X%0143i454HRZ'!s4$5!u0C!t$110!t$9i464WlbspB2146i474L22!w<$47i484L21!xl$48!~~Ci494L20!zD$49!sTE:4L2!s4%4:!sTE;4L19!wz%;!sTE<4L18!u<%<!sTE=4L17!u\%=!sTE>4L16!u\%>!sTE?4L16!u\%?!y$E@4L12!sT%@!sTEA4L1!;h/$4A!tXEB4L10!v2%B!sTEC3L9!v1%C!sS?!yY%D5HSPL!s5$4DpB013{i4E3Hol!sh$Ei4F3Hao!s3$F!zvCi4G4Eout!sT$G!sTEH3Ein!sS$H!vQEI2Lh!sR$I!sREJ2Lp!sR$J!sREK2Lw!sR$K!sRCp!#6I0!}s>!#6B,!sL?~!sLG!#5lD!sL$1!u4G!#5^D!sL$!#5WC!t`H!#4oEL3A56!z:$Li4M3A!#<R$4Mi4N3A!4G/$4Ni4O3A0!s@%Oi4P3A0!s@%Pi4Q3A01!s3$Q!u|%i4R3SST!s3$R!xkES3SPB!sS$S!v^~!v^4!v>1!tm=T3SSS!sS$T!sSEU3RTC!sS$U!sS?!w@%V4B47p!vX$Vi4W4B47z!s4$Wi4X4B47S!s4$X!sv$0i4Y3AS!#3[$Y!xkCi4Z3AS5!sS$Z!zzR0!wB~!wB&i4[3AS!#>U$[!woe!vm%\3HFK!vP$\i4]3HHI!s3$]i4^3Hfl!s3$^i4_3HKF!s3$_i4`3HIN!t/$`i4a4HOU!zu%a!w#Eb5Hstrm!sU$b!ugEc3H!{L&c!sSEd3HHD!sS$d!sSEe3HPV!sS$e!sSEf2HW!sR$f!sREg2H!{_%g!sREh3Hs!#8=$h!wpCpB013!#Ky${i4i2MF!s^$i!xvG!#GlDp!#GeGp!#8I0!sL:!xsC!u-$!#8iR!yg<j2Zs!sR$j!sxH!#5]~!#5]/!#Gh'0i4k2MP!s2$k!y%El2M!yU%l!tRH!#<'~!#<'3!ulE!u:%m3Hsc!sS$m!sS'!#CN<n3HS!#M[$ni4o3HRZ!s3$o!xiEp2H!~z%p!t4+!#=F;q4Hto!#Ce$qi4r4Hpo!#6G$ri4s4Hpo!s|$4si4t3Hav!s3$ti4u3Hpd!s3$ui4v4Hle!#C|$vi4w3P!$#p$4wi4x3P2!#G;$xi4y3P!$$8$4yi4z2P9!s2$zi4{3P!#H7%{i4|3P1!s@%|i4}3P!#Lo%}i4~3P1!#Ib$~i503P2!tx$50i512P!t4$51i524C40f!s4$2i534HSPL!s4$3i543HA!~~$54i553HDI!s3$5i563!u9&56i571X!s1$7i582M!th$58i592m!t@%9i5:4reg!|o$5:o").
Qed.

(** * The heap and the frame cells across changes confined away from them *)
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

(* the heap across writes inside deflate()'s own frame (DflA6a_E.heap_stepA's argument, with the frame for GD) *)
Lemma heap_frameH : forall m M, HEAP m -> agree_out [(SP, DEFL_FR6a)] m M -> (forall x, m x <> None -> M x <> None) ->
  HEAP M.
Proof.
  intros m M HHP Hag Hgr.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  assert (HagO : agree_out (ZRFo K S sp p zp ds (OLEN0 + AV0)) m M).
  { eapply agree_out_weaken; [exact Hag|]. unfold ZRFo, DEFL_FR6a in *. cbn [in_franges]. intros x Hx. lia. }
  apply (HFRAME L RNG st LB m M (DStA6a_Y.lz_ivlsA (ZRFo K S sp p zp ds (OLEN0 + AV0))) HHP).
  - exact (DStA6a_Y.munch_of_agreeA _ _ _ HagO).
  - exact (ShadowKitA.wmono_grow s6a_segs m M Hgr).
  - apply (DStA6a_Y.forall_ivlsA (AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096))).
    apply (DStA6a_Y.lz_client_rngA CI LB K S sp p zp ds (OLEN0 + AV0)); [exact HATOP | lia | lia | exact HLIVE].
Qed.

(* a cell in deflate()'s frame [SP, sp) across a change confined elsewhere *)
Lemma top_cellH : forall F m M, agree_out F m M -> (forall x, in_franges F x -> ~ (SP <= x < sp)) ->
  forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v.
Proof. pose proof HATOP as HATOP_keep; clear HATOP_keep.
  intros F m M Hag HFx a w v Ha0 Ha1 Hc. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  apply (cell_agree_out s6a_segs F m M a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. apply (HFx x Hin). lia.
Qed.

(* FRMSD and SPLD from cell to cell *)
Lemma frame_cellsH : forall m M (regs0 : bvmap 5 word),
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

(** * EXTRA's inline flush_pending, the instance of DeflIfpA.ifp_stmtA at +0x1324 -> +0x1468: s7 = &strm->state,
    s5 = the shadow base, s8 = &s->pending at entry; s8 kept, s1 = s, s3 = &s->pending, s6 its shadow byte and
    SP + 32 = &strm->total_out at the join. zlib 1.4 (                  , a14.dis +0x1330 .. +0x1458): +0x1330 ->
    +0x145c; s7 = &strm->state, s2 = the shadow base, s10 = &strm->avail_out, s8 = &strm->next_out at entry, all
    kept (and s11, EXTRA's left); s5 = s, s1 = &s->pending, s9 its shadow byte and SP + 40 = &strm->total_out at
    the join *)
(* r2 (unit-d       ): the stage's own frame cells ride through the copy as FC, kept by any change that keeps
   every cell in [SP + 40, sp) (the copy's one frame store is the spill at SP + 32). zlib 1.4: every cell off
   [SP + 40, SP + 48) (the spill is at SP + 40) *)
Variable FC : (word -> option byte) -> Prop.
Hypothesis HFCk : forall m M,
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> (a + Z.of_nat w <= SP + 40 \/ SP + 48 <= a) ->
     cell s6a_segs m a w v -> cell s6a_segs M a w v) ->
  FC m -> FC M.

Definition EXT_PRE (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  getr regs 23 = zw (strm + 56) /\ getr regs 18 = zw 2147450880 /\ getr regs 26 = zw (strm + 32)
  /\ getr regs 24 = zw (strm + 24) /\ FC m.
Definition EXT_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 25; 28; 29; 30; 31]%bv.
Definition EXT_OUT (regs R : bvmap 5 word) (M : word -> option byte) : Prop :=
  getr R 21 = zw S /\ getr R 9 = zw (S + 40) /\ getr R 25 = zw ((S + 40) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs M (SP + 40) 8 (strm + 40) /\ FC M.

Theorem ifp_extA : DeflIfpA.ifp_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB
  ((waddr! (AddrA.f_deflate + 0x1330)) : word) ((waddr! (AddrA.f_deflate + 0x145c)) : word) EXT_PRE EXT_CLOB EXT_OUT.
Proof.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL HHP P2 (P23 & P18 & P26 & P24 & HFC)
         (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs. pose proof HK96 as HK96'.
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK, HKF, HK96'.
  (* s = strm->state, to the _tr_flush_bits call *)
  destruct (DflA6a_T.fxaA ROM mem S p zp ds flush ra sp RNG K HA HF regs m1 m Y HDI HAF P23 P2)
    as (R1 & Hms1 & A10 & A21 & A1 & Hfr1).
  (* _tr_flush_bits *)
  destruct (call_bits6aF ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF TFBITS R1 m1 m Y
              ((waddr! (AddrA.f_deflate + 0x133c)) : word) SP
              HDI HAF ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) ltac:(unfold FB_FRAME6a, DEFL_FR6a; lia) A10 A1
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact P2))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hfr2 & Hag2).
  pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                _ _ _ _ _ HHP HDI HDI2) as HHP2.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
  destruct (DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA m M2 _ regs0 Hag2
              ltac:(unfold Fbits6a, FB_FRAME6a, ds6_SIZE, DEFL_FR6a in *; intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia)
              HFR HSPL) as (HFR2 & HSPL2).
  assert (T2 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M2 a w v)
    by (apply (top_cellH _ _ _ Hag2);
        unfold Fbits6a, FB_FRAME6a, ds6_SIZE, DEFL_FR6a in *; intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia).
  pose proof (HFCk m M2 (fun a w v Ha Hw _ => T2 a w v Ha Hw) HFC) as HFC2.
  set (X1 := tr_flush_bits Y) in *.
  pose proof (FlushPendF6a.fp_len_equa X1 ltac:(lia) ltac:(lia)) as (_ & Gfl1 & Gfl2).
  (* the return, to the __asan_memcpy call or the join *)
  destruct (DflA6a_T.fxcA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 X1 HDI2 HAF2 HFR2 HSPL2
              ltac:(rewrite (Hfr2 21%bv eq_refl); exact A21)
              ltac:(rewrite (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); exact P18)
              ltac:(rewrite (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact P2)
              ltac:(rewrite (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); exact P26)
              ltac:(rewrite (Hfr2 24%bv eq_refl), (Hfr1 24%bv eq_refl); exact P24)
              ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & M3 & m1c & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & C40f & C40k & Hagc & HagM & GrM
        & B21 & B18 & B2 & B9 & B25 & B20 & Bnz & Hfr3).
  pose proof (heap_frameH M2 M3 HHP2 HagM GrM) as HHP3.
  pose proof (HFCk M2 M3 C40k HFC2) as HFC3.
  assert (K24 : getr R3 24 = getr regs 24)
    by (rewrite (Hfr3 24%bv eq_refl), (Hfr2 24%bv eq_refl), (Hfr1 24%bv eq_refl); reflexivity).
  assert (K26 : getr R3 26 = getr regs 26)
    by (rewrite (Hfr3 26%bv eq_refl), (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); reflexivity).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold DflA6a_T.fxc_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - (* nothing to copy *)
    exists R3, M3, m1c. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [exact Hagc|]. split; [exact HDI3|]. split; [exact HAF3|]. split; [exact HFR3|]. split; [exact HSPL3|].
    split; [exact HHP3|].
    split; [unfold EXT_CLOB; reg_frame|].
    unfold EXT_OUT. split; [exact B21|]. split; [exact B9|]. split; [exact B25|].
    split; [exact C40f | exact HFC3].
  - apply Z.eqb_neq in Efl.
    destruct (Bnz Efl) as (B10 & B11 & B12 & B19 & B22 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    (* __asan_memcpy(next_out, pending_out, len) *)
    destruct (call_amc6aF ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF AMEMCPY R3 m1c M3 X1 n
                ((waddr! (AddrA.f_deflate + 0x13bc)) : word) SP
                HDI3 HAF3 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DEFL_FR6a; lia) B1 B2 B10 B11 B12)
      as (R4 & M3' & Hms4 & Hag4 & C10 & C2 & Hfr4 & HGR4).
    set (olen := Z.of_nat (length (cs_out_rev (ds_strm X1)))) in *.
    set (bs := fbytes (arr_get (ds_pending_buf X1)) (ds_pending_out X1) n) in *.
    set (M3o := wbytes M3 (zw (OUTB + olen)) bs) in *.
    assert (LB0 : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    pose proof HDI3 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _).
    pose proof HC3 as (_ & _ & _ & _ & Eout & Hao & Hol).
    apartF 0%nat 7%nat A07. apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16.
    assert (HDI3o : DI M3o M3o X1).
    { apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1c M3 X1 bs HDI3). lia. }
    assert (HAF3o : AF M3o).
    { apply (AF_wbytes_out _ _ _ _ _ _ _ _ _ _ _ HA M3 (OUTB + olen) bs HAF3); lia. }
    assert (WIN : forall x, in_franges [(SP - AM_STK, AM_STK)] x -> sp - K <= x < sp - FR)
      by (intros x [Hx|[]]; unfold AM_STK, DEFL_FR6a in *; lia).
    assert (HG3 : forall x, M3o x <> None -> M3' x <> None).
    { intros x Hx. destruct (in_franges_dec [(SP - AM_STK, AM_STK)] (bv_unsigned x)) as [Hin|Hout].
      - apply HGR4. subst M3o. cbn in Hin. unfold AM_STK in Hin.
        rewrite (wbytes_inside M3 (OUTB + olen) bs x) in Hx; [exact Hx | lia | lia | lia].
      - rewrite (Hag4 x Hout). exact Hx. }
    assert (HDI3' : DI M3o M3' X1).
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA M3o M3o M3' X1 _ HDI3o Hag4 WIN); [| exact HG3].
      pose proof HDI3o as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
      intros x [Hin|[]]. apply MF3. unfold AM_STK in Hin. lia. }
    assert (HAF3' : AF M3').
    { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm X1) M3o M3' HAF3o Hag4); [| lia].
      intros x Hx. specialize (WIN x Hx). unfold DeflKit6a.GDo. cbn [in_franges]. left. lia. }
    (* the frame cells across memcpy: it writes below SP and in the output buffer *)
    assert (T3 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M3 a w v -> cell s6a_segs M3' a w v).
    { intros a w v Ha0 Ha1 Hc.
      apply (top_cellH _ _ _ Hag4); [intros x [Hx|[]]; cbn in Hx; unfold AM_STK in Hx; lia | lia | lia |].
      subst M3o. apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia]. }
    destruct (frame_cellsH M3 M3' regs0 T3 HFR3 HSPL3) as (HFR3' & HSPL3').
    pose proof (T3 (SP + 40) 8%nat (strm + 40) ltac:(lia) ltac:(cbn; lia) C40f) as C40f'.
    pose proof (HFCk M3 M3' (fun a w v Ha Hw _ => T3 a w v Ha Hw) HFC3) as HFC3'.
    (* the copy's tail *)
    destruct (fxdA R4 M3o M3' X1 (Z.of_nat n) HDI3' HAF3' HSPL3' C40f' C2
                ltac:(rewrite (Hfr4 21%bv eq_refl); exact B21) ltac:(rewrite (Hfr4 18%bv eq_refl); exact B18)
                ltac:(rewrite (Hfr4 24%bv eq_refl), K24; exact P24) ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                ltac:(rewrite (Hfr4 20%bv eq_refl); exact B20) ltac:(rewrite (Hfr4 9%bv eq_refl); exact B9)
                ltac:(rewrite (Hfr4 25%bv eq_refl); exact B25) ltac:(rewrite (Hfr4 22%bv eq_refl); exact B22)
                ltac:(rewrite (Hfr4 26%bv eq_refl), K26; exact P26)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & Hfr5).
    (* the final memory: fp_finish's tower over memcpy's write, carried across the window and reordered *)
    pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1c M3 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI3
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
    assert (HD6' : DI m1c (TC (TU M3o)) (fp_tail X1 (Z.of_nat n))) by exact HD6.
    assert (AGU : agree_out [(SP - AM_STK, AM_STK)] (TC (TU M3o)) (TC (TU M3'))).
    { unfold TC, TU. destruct (_ =? 0); repeat apply FlushPendF6a.agree_out_wbytes2; exact Hag4. }
    assert (GRU : forall x, TC (TU M3o) x <> None -> TC (TU M3') x <> None).
    { unfold TC, TU. destruct (_ =? 0); repeat apply FlushPendF6a.grows_wbytes2; exact HG3. }
    assert (MFU : forall x : word, in_franges [(SP - AM_STK, AM_STK)] (bv_unsigned x) -> TC (TU M3o) x <> None).
    { pose proof HD6' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MFu & _) & _) & _).
      intros x [Hin|[]]. apply MFu. unfold AM_STK in Hin. lia. }
    pose proof (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1c _ _ _ _ HD6' AGU WIN MFU GRU) as HDu.
    assert (EQT : forall x, fx_tower M3' X1 (Z.of_nat n) x = TC (TU M3') x).
    { intros x. unfold fx_tower, TC, TU. cbv zeta. fold olen.
      destruct (_ =? 0).
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_local.
        apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia. }
    pose proof (FlushPendF6a.DI_ext6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1c _ _ _ HDu EQT) as HDI5.
    assert (AGT : agree_out [(strm, 112); (S, 5968)] M3' (fx_tower M3' X1 (Z.of_nat n))).
    { unfold fx_tower. cbv zeta. destruct (_ =? 0);
        repeat (apply agree_out_wbytes;
                [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn;
                    first [ apply sub_franges_here; lia | apply sub_franges_later; apply sub_franges_here; lia ] ]);
        apply agree_out_refl. }
    assert (HAF5 : AF (fx_tower M3' X1 (Z.of_nat n))).
    { pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).
      unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in AS1, AS6.
      apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ M3' _ HAF3' AGT).
      - intros x [Hx|[Hx|[]]]; unfold SHB, HIGHMEM_LO; lia.
      - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. cbn [in_franges].
        destruct Hx as [Hx|[Hx|[]]]; [do 6 right; left | right; left]; unfold ds6_SIZE, zsl_SIZE; lia. }
    assert (T5 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp ->
                 cell s6a_segs M3' a w v -> cell s6a_segs (fx_tower M3' X1 (Z.of_nat n)) a w v).
    { apply (top_cellH _ _ _ AGT). intros x [Hx|[Hx|[]]]; cbn in Hx; lia. }
    destruct (frame_cellsH _ _ regs0 T5 HFR3' HSPL3') as (HFR5 & HSPL5).
    pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                  _ _ _ _ _ HHP3 HDI3 HDI5) as HHP5.
    exists R5, (fx_tower M3' X1 (Z.of_nat n)), m1c. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [exact Hagc|]. split; [exact HDI5|]. split; [exact HAF5|]. split; [exact HFR5|]. split; [exact HSPL5|].
    split; [exact HHP5|].
    split; [unfold EXT_CLOB; reg_frame|].
    unfold EXT_OUT. split; [rewrite (Hfr5 21%bv eq_refl), (Hfr4 21%bv eq_refl); exact B21|].
    split; [rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact B9|].
    split; [rewrite (Hfr5 25%bv eq_refl), (Hfr4 25%bv eq_refl); exact B25|].
    split; [exact (T5 (SP + 40) 8%nat (strm + 40) ltac:(lia) ltac:(cbn; lia) C40f')|].
    exact (HFCk M3' _ (fun a w v Ha Hw _ => T5 a w v Ha Hw) HFC3').
Qed.

End Walk.
End FXG.
