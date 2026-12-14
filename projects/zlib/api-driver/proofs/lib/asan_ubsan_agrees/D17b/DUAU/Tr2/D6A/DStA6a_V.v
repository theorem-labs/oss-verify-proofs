(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                          re-walked on Both (frame 240): f5aA +0xec4 -> flush_pending (ret +0xf00), f5A (flush_pending CALLED, FlushPendF6a.call_fpA), f5eA +0xf00 -> +0xf24, epiA +0xf24 -> ra. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.    
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_V () := KReplay.lz_vm "#%GBC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DStA6a_1?DSTORED_FRAME6a!t2w<!t2,!t/p:!v;&A6a4AF!u2y4SPLA!z525Logic2eq00C8!z,[PropExec4getrK!{aD!|v>1Z!|o/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=po!s}>sub!we83and00!s^<2le!vp@1C!#3Ow>ds_block_start!tm>t!wZ_7BitsLib2BR!{{n6Segs6a8s6a_segs!#5>xF!y=>mul!w^}lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_!yH$!t-x<ds_hash!t1$!#9|9x00I!#31Z4LibA5ExecF7mstepsF!#:rgmkst!#4#t7s6a_romC>!t$l!#=~&V3FXG4Walk7f5a_mem!#6}^8DSLayout6p!z;$!#F5;4bool00!t:_9!#<m$Tac6reg_inK!t;<list!#>i3!sF31K!t{A2!#:6f6BR_out!w&h;dsl_scalars!swh:dsl_arrays!~4l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#Dl7notK!#P{B2!vDf5cell!xyi8p!#>D%!u/<3na!~_?!sE$!#Fwl6ZIface7arr_len!s~xget!#7Ojprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#=6n<DeflBlkApi6a:zsl_outA!#T?o!#Gm+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_fact!z>i6zp_ou!#RW<6of_natC!#6z;length!#H=x:cs_out_!#LZ{<cs_avail!#A4c!vn'5zp_in!t|y8cs!#31s!yr,5dsh_K!t%x9dsh_flush!#bLx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~+&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#Crd!|-'8z!#Dh&!#gCmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#K$75proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#q<A7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#Ske!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!vg_!#x3,6szwrap!#EIx;!#GG'in!#re<ltb!tMyCds!#[a-_!#rj{5UBT_dI!t%m7TrApi6a3UBT!$,Xo!t#'6ubt_S1!t$|8!#Oy<modulo!tHv9ubt_strm1!t'~m8!t'v7ubt_pb!u-w8ubt_win1!#I@_@DeflSlow6_1_free6wf_wsz!s{ulb!$#ox8!#i6$_iC4!zW&9micromega;ZifyClasses;rew_iff_rev!#Cp2Peano2lt!siB5mkrelI!#en?!$-I34Znat5Nat2Z6inj_lt!$1{72eq01!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sWJmod!sW2!~A;>pow_po!tX'!#{07!$4<$!$1H<:pow!sf9!vh,:comparison!sp>7!sL%eI!uV5:ZM!x/,!s\$!z,$!$?@=!#vT$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#{oA1!sxA=!sx0C!xo<4find!#d=;3fs!#dZ,5Lists7ListDef3nth!x;=prod!$#`]!#75'!#iU%_free3ZRFK!t@A1!uA=snd!#M;@;bv_unsigned!#8Axapart_ij!#GQ_FillWinMem5!sv$!w&q:zr_!#`V%!uzn4DS6a@ds6a!$?E/!t/r9!t/$strm!#Xa76eq_ind!$3Fd3rdn!#}TC1!$RG:?!s<26BvBase=Z_to_le_bytes!#93<add_0_rK!}L:6Forall02I!#R6^!#NM$8sidecond!$2a`!st+c_deno!#nW_!$3U+3mkE!~K=app!t5i6NoVa!$%x`!ss,2F!$6Ji3F0'K!xOo5K!#Tlh4expr0:!stp3!stp2!stp1!wLp1K!$^[?5Instr;branch_!sX$!uDq=!uDp3!stf6!#:&$0!#Q@n9!#]K$Sym6sh0_rd!#Gc?2!#GEE8!sJF5!#EAH3!#F3D!t`G3!uJ@3!shF6!tWE!tzF7!sIE4!$JW8or00!#<1Rbytes_le_to_Z!#bni2!$>b`!#7Z+=symex_read_le!#@078!#@0$_r!yBI1!#>d;9mod_small!#UqA9and_morph!sOB6eq_if!$?t88!#WE$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#XCDapp!#ur<2!#aG<ltb_ge!#Ba<div_mo!$[N<=mod_pos_boun!sMBneg!sM25!ue%PreOmega1Z;div_0_r_ext!sL>mod!sL'!yU6!#VX:2!z%D5Psatz!~n8!sO8!sxL4!~z>3Pol!$g{A3!t6K5!sOK7!vVN1!sRN!#6mF!#6#E5!#6#75False00!#J/B1!#I9e9scs!#I:n=!tj%_of_rev!#b>73and!u2a!t=,7pins_okI!#Ajn0!#9^jvv!u\i8vb_go!#Kzk8f!sup7rg!su$I!#DJl!#QSf7flat_ok!sqf6sok_ok!#@JJ>Riscv!sE+8store!tXb!w5,>!#?[$!s{'!#3H2!#mW%e!#lmEe!#<^A7!#nf%!#<E<to_na!#3@i8!y]&!zT]!$h&,6acc_in!sqg<rng_acc_litZ!$g/~k4FRsd!t0~lk3FRs!t/~!t/$!$}q_7!x}%F7accs!|Ab!sr'8run_accs!#Qse3cfg01!#5@e5aview!$kOj;entry!%2J$!vQg<symexF!#nt%!ude9sym!%48%!v[g6s!uf$!$;s]!sr5!tfg!u]-!#:`f3run!%7^=N00!#od@5bv_eq!#<9fregs!#<9j_reg!#?`jchang!#T|j7sr_pi!$p4`!~<'sr_id!vMginv!w?i4s_pc!snf9mem!#JOd!vF+_log!#qu[7CatExec6wbytes!$-L9x!#y93!#Z9+tra!x_h6s!$m0c!zG,:!$|E$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_L. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6A Require Import K34A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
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
Local Abbreviation SP := (sp - 240).
Local Abbreviation K := DSTORED_FRAME6a.
Local Abbreviation FR := DSTORED_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 4480) 4480.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.    
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.    
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.    
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ?A \/ ?B => is_arithZ A; is_arithZ B
  | ~ ?A => is_arithZ A
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith := LiaFastL.prune_arith_ctx.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_top : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.    
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

Local Ltac side_closer :=
  try solve [ assumption
            | lazymatch goal with |- ex _ => fail | |- context [_ / 2 ^ 3] => div_lia0 end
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
            | symexF_acc ].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Definition fp_hid (P : Prop) : Prop := P.
Local Ltac fp_hide :=
  repeat match goal with
         | H : ?P |- _ =>
             lazymatch P with
             | fp_hid _ => fail
             | context [_ \/ _] => change (fp_hid P) in H
             end
         end.
Local Ltac fp_unhide := unfold fp_hid in *.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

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
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac obF_acc_cut :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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

Lemma cell_write_same_eq : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4 by lia; reflexivity
        | rewrite mod8_off by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | lazymatch goal with |- context [ds_pending_buf_size ds - 5 <? ds_w_size ds] =>
            destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds));
            repeat (rewrite (szwrap_small 32) by lia); lia end
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_off : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof using .    
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof using .    
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 240, HB1 : sp - 240 + 240 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_off; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSTORED_FRAME6a in H.

Lemma wbytes_localA : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .    
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.    
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSTORED_FR6a, DSTORED_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSTORED_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localA; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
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
          pose proof (DI_st_top2 mb M1 X a bs H1 ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_top M1 a bs H1' ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

Local Abbreviation FRMSA := (DStA6a_1.FRMSA sp).
Local Abbreviation SPLA := (DStA6a_1.SPLA S ds flush sp).
Local Abbreviation HREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_1.HREGSA S sp).

(* the facts a run reads: DI and AF on the run's memory, the frame's spills, the loop's registers *)
Local Ltac open_m HDI HAF HSPL HRG :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSTORED_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L48 & L56 & L32 & L24 & L40 & L72 & L120 & L88 & L128 & L16 & L64 & L96 & L104 & L8
                      & L80);
  unfold cell in *;
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2);
  let U := fresh "U" in pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U;
  pose proof (ubt_S1 _ _ U) as US1; pose proof (ubt_S8 _ _ U) as US8; pose proof (ubt_strm1 _ _ U) as UT1;
  pose proof (ubt_strm8 _ _ U) as UT8; pose proof (ubt_pb1 _ _ U) as UPB; pose proof (ubt_win1 _ _ U) as UW1;
  clear U;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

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

(* a lw-loaded value compared unsigned: for values >= 2^31 the 64-bit value is huge *)
Local Ltac u64_side :=
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [(?a - ?b) mod 2 ^ 32] => rewrite (Z.mod_small (a - b) (2 ^ 32)) by lia end;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

(* a register-only run's end: the registers it keeps (HREGSA), the values it sets, its frame *)
Local Ltac blk_fin1 :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | match goal with |- ?g => idtac "REGFAIL" g end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.


Local Ltac open_m2 HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSTORED_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L48 & L56 & L32 & L24 & L40 & L72 & L120 & L88 & L128 & L16 & L64 & L96 & L104 & L8
                      & L80);
  unfold cell in *;
  let U := fresh "U" in pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U;
  pose proof (ubt_S1 _ _ U) as US1; pose proof (ubt_S8 _ _ U) as US8; pose proof (ubt_strm1 _ _ U) as UT1;
  pose proof (ubt_strm8 _ _ U) as UT8; pose proof (ubt_pb1 _ _ U) as UPB; pose proof (ubt_win1 _ _ U) as UW1;
  clear U;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let T := fresh "T" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGRm x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation AF_wbytes_S := (DStA6a_L.AF_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation TOPA_wbytes_S := (DStA6a_L.TOPA_wbytes_S ROM mem S p zp ds flush ra sp HA).

Local Ltac s_post :=
  repeat first [ apply AF_wbytes_S; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia]
               | eapply DStA6a_4.TOPA_trans; [ | apply TOPA_wbytes_S; [lia | rewrite ?length_Z_to_le_bytes; cbn; lia]] ].

(* both: the walk's frame [SP, sp) across a CALL (flush_pending): two DI facts over one base memory agree on the
   frame, which lies outside the lz write-set GDo (DeflKit6a.top_keep, both ways; DStA6a_E.DI_topA's) *)
Lemma DI_topV : forall m1 Ma Mb Xa Xb, DI m1 Ma Xa -> DI m1 Mb Xb ->
  forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Ma a w v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb a w v.
Proof using HH.    
  intros m1 Ma Mb Xa Xb Ha Hb a w v Ha0 Ha1 Hc.
  apply (top_keep _ _ _ _ _ _ _ _ _ _ _ HH m1 Mb Xb a w v Hb); [| unfold DSTORED_FR6a; lia | exact Ha1].
  pose proof Ha as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  unfold DSTORED_FRAME6a, DSTORED_FR6a in *.
  apply (cell_agree_out s6a_segs (DeflKit6a.GDo S p zp ds sp K FR (ds_strm Xa)) Ma m1 a w v
           (fun x Hx => eq_sym (HAG x Hx))); [| lia | lia | exact Hc].
  intros x Hx Hin. exact (DeflKit6a.out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ x Hin ltac:(lia) ltac:(lia)).
Qed.

(* both (                       ): the fin tail's stops (DStA6a_U.dsCAu's list) *)
Definition dsCAv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd38)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd80));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xe2c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xec4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf00));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf24));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_bits; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Local Ltac run_genv pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAv in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_genv_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAv in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac shd_close :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with H1 : amem_rng ?a ?n, H2 : amem_rng ?b ?k |- _ =>
                apply (DStA6a_I.shadow_apart_amemI a n b k x lo hi H1 H2); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end
            | match goal with H1 : amem_rng ?a ?n |- _ =>
                apply (DStA6a_I.shadow_apart_amemI a n a n x lo hi H1 H1); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end ]
  end.
Local Ltac open_amem :=
  let AS1 := fresh "AS1" in let AS6 := fresh "AS6" in
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).

(* ubsan's signed-overflow test on a 64-bit add: the two 0 / 1 flags agree *)
Local Ltac ovf_side :=
  lazymatch goal with
  | |- (if _ <? _ then 1 else 0) = (if _ <? _ then 1 else 0) =>
      rewrite ?(szwrap_small 64) by lia;
      repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
      first [reflexivity | exfalso; lia]
  end.

(** * +0xec4 (both, _tr_stored_block's return): block_start += len (`+0xed0 add`, ubsan's overflow test `+0xedc bne`,
    `+0xee8 sd`); s5 := S + 5928 (`+0xef0 ld`); flush_pending(strm) (`+0xefc jal`), ret +0xf00 *)
Definition f5a_mem (m : word -> option byte) (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (len : Z) : word -> option byte :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 152)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start Y + len)).

Lemma f5aA : forall regs m1 m Y len,
  DI m1 m Y -> AF m -> SPLA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 152) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 152) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start Y < 2 ^ 31 -> 0 <= len < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xec4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) (f5a_mem m Y len) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf00)) : word)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5928)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 21]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.    
  ltac2:(KReplay.run1z (kr_t_DStA6a_V ()) [] "#4Vqp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007JS1Eg008nS1Ff3f2f1O<g00:OS1G!s]:Q1EQ1Ff3O8g00;jS1H!sO%!sF$5flush!sN$f4O5g00=CS1I!uE%=]S1Jf7g00>dS1KQ!vO$?GS1L!uT$S1Mg00?eS1Ng00@AS1OQ15Q1MO2dO3O2g00@dS1Pp,1SO1O3Q!s~$Q1Jf8Q!st$Q1L!w4-1!w7+QO1S1RO1S1SO1S1TQ1NQ!t&&T!t&&Q1P!sd1!s%G1!s%O!tZ&UO1S1VO1S1WO1S1XO1!s$3S1Y!s;5!sG1Z!s,%[O1S1\!v#/9!v#11Q!z'%]O1S1^O1S1_!ur-_!ur,g00AnS1`g00BKS1ap,1Sg00BhS1b!ss'!u7&c!s6$!uG,dO2S1eO2S1fQ1[O2S1gO1S1h!te/:!te-!tZ$i!tU-i!wI/`p,1S!x64!sZ$jO1S1kO1S1lO1S1mO1S1nO2S1oO1S1p!t>/;!x~4!}V$qO1S1rO1S1s!tN-s!tN0Q1aQ1oQ!uH%t!uH&uO1S1v!t0/<!t0'c!sp-c!vo0CES1w!|@&!yp2!xn$xO1S1yO1S1z!vh%{O2S1|O1S1}!t9/=!uC-1Q!u;%~O1S20!tI,20!tI,f9O1O3g00CbS21g00D=S22g00DYS23g00E7S24f;O1!|a$F\S25Q!s7%Q1bQ!xO&WO1S26O2S27O2O2Q21Q22Q23f;O2Q25f;Q!s?%f;Q!#3sG!#3<%?f>f=O<Q!tg$G8S28g00H?S29!}5:1!s/-!s%5R!|&42:O!|?52;!~;=1Q2:O1S2<!s\5=!tb<!sT7>g00IZ!uu=O6S2?!vB1g00K2S2@g00KOS2A!sV$O1!tE$7O1O2S2Bf?f>O;!vO%M4S2C!w3M@f?g00NLS2Df>O1g00OlS2E!s2&QJS2F!s2&RhS2Gf>O1O?Q21!z:$Cg00TFS2Hf>O1Q2H!tj&O3!sG/UfS2I!sG%I!sG,!sD$Q2A!s?%!uL'O3O2O2!z2$WIS2JQ1>Q1>!uO%WcS2KQ29p,3RNGg00Y1S2Lp,2fxfC!{f$<!wR-1!y,'!#6j:l!w\,MO1S2N!wt3O1S2OQ1NO3S2PfAg00Z8S2QO5Q!tD'0!tD42!tD-!tS5m!t15!t9,R!t9&Sg00[RS2TfAf@f?O3Q2QO5O4!vq'!~N$0!~N-qO1!sa&U!#3]&]7S2Vp,1p!t%%WO3S2X!sg<3!sg+YO2!uIC!{P71k!uC3Z!uV5[!t2&\O3S2]!t[820!sJ&^!#88?!~P54O1S2_O1S2`O1S2a!t@%b!tO1cO2S2dO1S2eO3S2fQ16Q15O1S2gQ1Ig00^CS2hg00^cS2if0g00`0S2jQ2gQ2YQ!s/&U!s/&!v]+2_!v]&!s?31R!s?12^g00`PS2kQ2g!{Q$!s$&S2l!{X$a0S2mO3S2n!v9,2f!~@$oQ1JfEf1O2O3!#C]$i201rpB1120!|A%O2i211RpB0121O2f0Q28Q29Q2;Q2=Q2>Q!#3_2Q2BfAf@O;Q21Q!#39NCfBQ2DfAO1Q2E!s,%F!s,%GfA!~}0Q2H!s?%!~x6Q2I!sB%!~s7A!~s7!tvSDfCQ2DfB!tv%!s,$F!s,%GfB!tv4B!tv>B!tv;B!tv5Q!#4d,Q!#4_,!#3<'GQ2PfEQ!#3P12SQ2TfEfDfC!~Q0!}n%!|?%2f!y^$!y5'!y+%I!y+/!y#1!xz/!vVNFfEQ2DfD!vV%!s,$F!s,%GfD!vV4E!vV>E!vV;E!vV7!s{-F!s{>F!s{;F!s{3!wQDKQ2PfI!wQ9IfHfG!wQQM!wQH!u[+H!u[>I!u[;I!u[5!s]-J!s];J!s]1!v8DOQ2PfM!v89MfLfK!v8QQ!v8OIfL!u=;M!u=1g00aP!#5;COfN!#D~+b[S2p!sY/fO!sR'fNO8!sK%clS2qQ29!sB%fN!u\$g00e<S2rfNO1!s5%fYS2s!sM'p!sM,ghS2t!tY+fO!xJ$g00i5S2u!sz%g00j?S2v!xe%2ufOg00kMS2w!#=M$Q2BO3!#Rp$l`S2x!uy$A!sw&0O1g00m9S2yQ1@O1S2zO3O1S2{Q!sP'!w8$1Q!s?%!#9$&21x!wB$!w@&!s$'!tP$!v21P!v2+O!v2$Q!v,%!s=$fO!xc&rfO!v$$Q!u{%P!sV&!sC%!uv-P!u[+!sf$Q!ul-PQ!ug3Q!u;/R!u;4!u65!{1DTQ2PfR!{19RfQ!tm%!{1MV!#6nH!vn1R!vn+Q!vn/S!vn$R!vn+R!vn/!sV%R!vn5S!v]+S!vn3S!vnAU!vnH!tl'T!tl$S!tl+S!tl/T!tl$S!tl5T!t[+T!tl3T!tlAV!tlD!xZDXQ2PfV!xZ9VfU!tk%!xZMZ!xZI!vL$V!vL$U!vL+V!vL/W!vL$V!vL5W!v;+W!vL3W!vLAY!vLF!tW$W!tW/X!tW$W!tW5X!tF+X!tW3X!tWAZ!tWB!w{D\Q2PfZ!w{9ZfY!ti%!w{M^!w{IrfY!v7/[!v7$Z!v75[!u~+[!v73[!v7A]!v7D!tK'\!tK$[!tK5\!t:+\!tK3\!tKA^!tK@!wZD`Q2Pf^!wZ9^f]!tg%!wZMb!wZI!v'$^!v'$]!v'5_!ur+_!v'3_!v'Aa!v'B!t61`!s}+`!t63`!t6Ab!t6>!w9DdQ2Pfb!w99bfa!te%!w9Mf!w9I!un-b!u]+c!un3c!unAe!un@!sh$d!sy3d!syAf!sy<!vgDhQ2Pff!vg9ffefd!vgQj!vgIuff!uY3g!uYAi!uY>!sf$h!sfAj!sf:!v?DlQ2Pfj!v?9jfifh!v?Qn!v?Kj!uFAm!uF:fV!#QuOmflQ2DfkO1Q2E!s,%F!s,%Gfk!#Qu%g00m[S2|Q29fmg00ndS2}!ti&!#^Q%g0102S2~g010QS30!s8$10S31Q1CQ2Dfl!#j;$12HS32!s:/O7!vI$!t''13`S33!t''cQ2~Q2~Q30O1O1S34Q!sw&E!sc%Q!sr&E!sr94lS35!sr,!se,F!se1F!se-g0168S36!sj$Q!#aO&!v[&1SQ2G!sS$6!sQ%7IS37!sQ$!sH$!sD'4!sD%8XS38!sA23!sA%:;S39!wmMnfm!sg'<g01;WS3:!sK$!vf&!uy&!uA&!sQ'5!yp'!#6QGqQ2Pfo!{O9ofnfm!{OQs!{OI!ws$oQ!yg3!xd'!wx'Dfn!wx/!s5&!x_/pQ!yN/!yA/o!yA1o!s`6!y<:!s`0F!s`/!y7%p!y79o!y7&Q!y2%p!xo+o!y2&Q38!s<23!s<$!y$Nqf!sb+<Q!x{-o!x{%!s,$!u$$!sL'!x{2!us'q!vU<p!vU1p!vU3q!vU<!s`0F!s`/!vU%q!vU9p!vU1q!v?+p!vU-!s<1!vUTrfq!sb'!vU0p!vU%!s,$!u$$!sL'5!|PNuQ2Pfs!|P9sfrfq!|PQw!|PNs!x5<r!x51r!x53t!x5<s!x51s!x53t!x59s!x51t!ww+s!x5-!s<1!x5Tuft!sb'!x50s!x5%!s,$!u$$!sL'5!{b7u!uq<t!uq1t!uq3u!uq9t!uq1u!u[+t!uq-!s<1!uqTvfu!sb'!uq0t!uq%!s,$!u$$!sL'5!z~LyQ2Pfw!z~9wfvfu!z~Q{!z~Nw!wQ<v!wQ1v!wQ3x!wQ9w!wQ1x!w;+w!wQ-!s<1!wQTyfx!sb'!wQ0w!wQ%!s,$F!s,%!sL%!wQ-!u5'y!u59x!u51y!tw+x!u5-!s<1!u5Tzfy!sb'!u50x!u5%!s,$F!s,%!sL%5!y^J}Q2Pf{!y^9{fzfy!y^Pp+01@!yaH!vp%{!vp9z!vp1|!vZ+{!vp-!s<1!vpT}f|!sb'!vp0{!vp%!s,$F!s,%!sL%5!x}-!te$}!tO+|!te-!s<1!teT~f}!sb'!te0|!te%!s,$F!s,%!sL%5!xUGp+01BQ2P!wf$!x[8!x$%~f}!x^TD!x^I7Q29!t3$!v>+~!vT,p+01A!s?'!sL$!vZV!u[$!sp$!sk-!vc/!s:&Q2E!s0+F!s0+!sX+5!xT+!te$B!te/A!teZC!sp$!sk-!te3A!te+A!te+A!te+A!te%!xTGF!xT&D!xT<D!t_,!xZTH!xZI!vW$D!vW/C!vWZ!s'$E!sk&D!vW6D!vW+D!vW+D!vW+D!vW'!tGTG!vk&!s-$E!tG6E!tG+E!tG+E!tG+EO1O5!wvGJ!wv&H!wv<H!t],!wvTL!wvI!v9QI!t~&!tb$G!v9$21g01=0S3;!sG$O1Q21!sz&!s6+Q2tg01>NS3<!t1@!t#&HO1O!y^$!u?$I!yT%2u!s3$Q!$DJ'EO2S3=Q1E!#Yl3p+01K!#dM@!x?1I!x?+I!x?+I!x?+I!x?KN!x?&L!x?<L!ti$!uQ$!x?TP!x?E!sB%f0Q!wS%K!wS2L!wS'Q!wNIK!wN'!sd&!wN-LQ!wA=N!#hhB!t`,M!t`RL!t`'N!sd%!t`-M!t`>O!#fJ>!xy1M!xy+M!xy+M!xy+M!xyKR!xy&P!xy<!sE$O!uB$!xyTT!xyM!w2,O!w2RO!w2'Q!t}$!w2/P!w2>R!#jVB!tNKP!tN'R!tS$!tN/Q!tN>S!#hP<!xX1Q!xX+Q!xX+Q!xX+Q!xXKV!xX&T!xX<!s'$S!u@$!xXTX!~SN!vxLR!vx'!th%!vx/T!vx>V!#lJAp+01U!sf>W!#lJ:!w^1U!w^+U!w^+U!w^+U!w^KZ!w^&X!w^<X!tc$!uP$!w^T\!w^O!v8$W!v8>Z!v8IX!v8+X!v8+X!v8+XO1O5g01?g!#=iB!$bK'ra!#=v-,2HHO<!ul$1Q22Q1E!sD$O2Q22!sN&!$X5'XO1S3>O2S3?O2S3@O2S3A!sa,23p,1SO2S3B!sp$!$K{5!$K~,!$Kc$!$K`/3CO2S3DQ!t,%EO2S3F!t,'5Q23!#hX'O2S3G!t2%!#hl+2@Q1c!$?-,2S3HO2!ss$O2S3I!tw/!#_x'!u^$Q1`!#`1+!s[0J!s[15!s[35!tJ1I!tJ-K!sm-L!sm0!#sB&!sm+!#sS-!s[,M!s[1V!uq,N!s^'!s:&!w&4UO1S3OO1S3PO1S3Q!v|%RO2S3S!v|&TO2S3U!t1/g01AIS3V!yK$!u[/!s8'Q1`g01BUS3Wg01C5S3XQ1Cg01CUQ2G!uq'!tp$YO1S3Zg01E6!sA3[O2S3\!u\+]!tN/FYS3^!tN-5!tN$!s8'!#\f$g01Gd!s{3_O2S3`!s{+aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3h!#JD%AQ3h!#3`F_!#3`%]!#3`;]p+01\p+01[!#3`Sa!#I-H!t{%1Q3FQ3g!u+Gc!u+&a!u+<ap+01`!uX$!u+Te!u+I!t{%1Q3IQ3f!u+Gg!u+&e!u+<ep+01d!uX$!u+Ti!u+I!t{%1Q3JQ3e!u+Gk!u+&i!u+<ip+01h!uX$!u+Tm!u+I!t{%1Q3LQ3d!u+Go!u+&m!u+<mp+01l!uX$!u+S21!u+I!t{%1Q3MQ3c!u+F23!u+%21!u+;21p+020!uX$!u+T5!u+I!t{%1Q3UQ3b!u+G7!u+&5!u+<5p+024!uX$!u+T9!u+I!t{%1Q3]Q3a!u+G;!u+&9!u+<9p+028!uX$!u+T=!u+I]Q3ag01IC!#@ud2Q23Q1F!#:~%FQ1EO2O2g01J^!t'i!sN'O2S3iQ22!s6'Q1L!$ex$3jO2S3k!tC$L=!tC]A!tC'g01MZQ3=!#C<71Q2`O1S3lO1S3mO2S3nO2S3o!tM$O4!tMU!$r{<11!%&X%!#Ca4p!u&,S3q!#\/$PWS3r!#Zz'3pO2S3s!s-&t!zb$rp,1Sg01QoS3uO2S3v!s=%!#C|+3HO2S3w!s=&!#CL/S3x!s='!#C-&3KO2S3y!sk'!#BV-S3z!s='!#B5%g01S9S3{O2S3|!sm$!#A@'!#@T$}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45!sz$tQ44!|yGC!|y&A!|y<Ap+02@p+02?!|yTE!|yI!t{%1Q3vQ43!u+GG!u+&E!u+<Ep+02D!uX$!u+T!$fUH!t{&1Q3wQ4!#jWF2K!u+&I!u+<Ip+02H!uX$!u+T!$d0H!t{&1Q3xQ41!u+GO!u+&M!u+<Mp+02L!uX$!u+T!$b|H!t{&1Q3yQ40!u+GS!u+&Q!u+<Qp+0!sJ%O!u+TU!u+I!t{%1Q3zQ3~!u+GW!u+&U!u+<Up+0!s0%S!u+TY!u+I!t{%1Q3|Q3}!u+G[!u+&Y!u+<Yp+02X!uX$!u+T]!u+I|Q3}!va%!%:x<!#8a$+02[!$h<%1TGS46p+02\O1!s8%UeS4!#y?%2!$UO$3u!t{%!s=,!#8Z/!sB3!#8_-!sB4!#8d,!sz4!#8i,!sB4!#S}&3{!sB%1CQ1CQ22!#8o+f1O2S48!#SH$!$zZ%49Q3\O2S4:!#Wt$f2O2S4;g01W9S4<!t,&af4f3O4!w#%S4=!w0+000i234len'!w>$3i242P!s2%4!vL%XLS4>!tu+!#pB'FO2S4?Q1w!w9%O2S4@O!sY&YcS4A!w9,!uA-^!uA0BQ22Q49Q3`O2S4CQ!tg1!t_%!tY/[FS4D!we53!vi$D!w&5!s?0!#<V/3!#[B%3_O2S4E!sK&]!#Um-_!zO'!zI'!s$5!|HG`!|H&^!|H<^!tI$!vM%!|HS!$[@H!{f%^!wS%!z2+_!{a9_!{a>_!{a>_!{a>_!{a>_!{a;48Q4:Q4;Q!{,+d!{,1F!yD>Q!zr+_Q4?Q!zZ&Q!zU%_!zU/4BQ4CQ!ssBD!v853!s?0!z49_!z43!z%+`!z%T!vQ-`!x$9`!x$>`!x$>`!x$>`!x$>`!x$Me!x$1G!x$H`!x$5`!x$6G!x$E`!x$;`!x$;`!x$<a!x$P!#3%Fd!#3%%b!#3%;b!tG$!uw%!#3%R!$c0H!xC+b!yr9c!yr>c!yr>c!yr>c!yr>c!yrMh!yr1H!yrHc!yr5c!yr6H!yrEc!yr;c!yr;c!yr<d!yrR!vO-d!wg>d!wg>d!wg>d!wg>d!wgMi!wg1I!wgHd!wg5d!wg6I!wgEd!wg;d!wg;d!wg<e!wgN!~YGh!~Y&f!~Y<f!tE$!uu%!~YSj!~YQf!yY>g!yY>g!yY>g!yY>g!yYMl!yY1J!yYHg!yY5g!yY6J!yYEg!yY;g!yY;g!yY<h!yYP!vM-h!wI>h!wI>h!wI>h!wIMm!wI1K!wIHh!wI5h!wI6K!wIEh!wI;h!wI;h!wI<i!wIL!}zGl!}z&j!}z<j!tC$!us%!}zSn!}zQj!y;>k!y;>k!y;>k!y;L30!y;1L!y;Hk!y;5k!y;6L!y;Ek!y;;k!y;;k!y;<l!y;N!vK-l!w'>l!w'>l!w'M1!w'1M!w'Hl!w'5l!w'6M!w'El!w';l!w';l!w'<m!w'J!}>F30!}>&n!}><n!tA$!uq%!}>R32!}>Qn!xu>o!xu>o!xuM4!xu1N!xuHo!xu5o!xu6N!xuEo!xu;o!xu;o!xu;30!xuL!vI,30!ve=30!veM5!ve1O!veG30!ve430!ve6O!veD30!ve:!uU2!s?0!ve;1!veH!|ZG4!|Z%32!|Z;32!t?$!uo%!|ZS6!|ZP32!xW>3!xWM8!xW1P!xWH3!xW53!xW6P!xWE3!xW;3!xW;3!xW<4!xWJ!vG-4!vGM9!vG1Q!vGH4!vG54!vG6Q!vGE4!vG;4!vG;4!vG<5!vGF!{vG8!{v&6!{v<6!t=$!um%!{vS:!{vQ6!x9M<!x91R!x9H7!x957!x96R!x9E7!x9;7!x9;7!x9<8!x9Fg01\a!~M'g01^Bg01^]!s8'!{y$g01`6!s83aK!s\-bVQ2jg01d3S4Sg01e=g01fGQ1<g01fmO2O1Q2kQ4SO1O3!vD$g01h!vF$8O1g01ia!s2&!td%fIO3!uZ$g01k@S4T!t:-lHS4U!%9k%!s%/34O1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[g01m_S4\O5Q!sv,Q4\Q!sA$o6S4]!$hB&!sF+9Q4UQ4[Q!s\19!s\%Q4]O!$R+F3=!{q&;!{q<;p+03:!t&$!{qT?!{qI!u3';!uI8<!uI-!v7%!&4P:!uG$O5!vE0>Q1`Q1|Q3RO2S4^Q4[!$6:'!sO9!$4&%SO1S4_O1O2S4`Q4[!$Pz4rO1S4aO1S4bO1S4cO2S4d!s{=3Q!ss%e!ss%Q1aQ4d!&-V$4!&0x%4g!tb>:O1S4hO2S4i!t]/TO2S4j!s^;!sD$k!t@-j!t@&l!t@&m!t@=4a!u#%n!zD$20IQ4hg021W!$M014o!vhA2Q1^!$7I%4pO2S4q!vm4!w/$1S4rO2S4s!su>z!t@%t!wW81Q1~!$8^'2S4u!tfD2Q2_!ti'v!s[%w!t%$!sH%Y!s@%x!snA;O1S4y!sd%z!w1-u!w1&{!w1&|!sm>9O1S4}O2S4~!tN'UO1S50!sZ>;O1S51O2S52Q4[Q2!z:;!vt$53!vQ;!$Xx$!%}V/O2S54!v[F11Q1QO1S55O1S56!sc,7!u},54!u}%58!u}%59!t#;MO2S5:Q4[Q!um$!u>5cO2S5;!ub$hQ1Cg0239S5<Q1wg023V!zR&Q3jO2S5=!$ZE-Q!s5/n010!s#$20000S5>!%@j0!s$3!#6DF!%%>%3!%%>;3@p+03?!uE$!#6DSD!#6DP@Q!#5=>AQ!#4}$!#4Y3AQ!#4I$!#433AQ!#3x$!#3l3AQ!#3a$!#3K3AQ4n!s?$o!s?5!~[$!~B4AQ!~2%!}j4AQ!}H%!};4AQ!|{%!|e4AQ!|R%!|J4AQ!|7:AQ!|+%!{Z4AQ!{0%!zr4AQ!zg7AQ!z\%!yhE!sq-B!wV;B!wV;B!wV;B!wV;B!wV;B!wV;B!wV;B!wV;B!wV;B!wV;B!wV;B!wV;B!wV;B!wV8B!wVH!~>G!%/$%3!%/$;3Dp+03C!tD$!~>TH!~>QD!yH;E!yH;E!yH;E!yH;E!yH;E!yH;E!yH;E!yH;E!yH;E!yH;E!yH;E!yH;E!yH;E!yH8E!yHJ!so-F!w;;F!w;;F!w;;F!w;;F!w;;F!w;;F!w;;F!w;;F!w;;F!w;;F!w;;F!w;;F!w;8F!w;F!}[G!%4e%3!%4e;3Hp+03G!tB$!}[TL!}[QH!y,;I!y,;I!y,;I!y,;I!y,;I!y,;I!y,;I!y,;I!y,;I!y,;I!y,;I!y,;I!y,8I!y,H!sm-J!vx;J!vx;J!vx;J!vx;J!vx;J!vx;J!vx;J!vx;J!vx;J!vx;J!vx;J!vx8J!vxD!|}G!%9K%3!%9K;3Lp+03K!t@$!|}TP!|}QL!xj;M!xj;M!xj;M!xj;M!xj;M!xj;M!xj;M!xj;M!xj;M!xj;M!xj;M!xj8M!xjF!sk-N!v];N!v];N!v];N!v];N!v];N!v];N!v];N!v];N!v];N!v];N!v]8N!v]B!|GG!%<q%3!%<q;3!sE$O!t>$!|GTT!|GQP!xO;Q!xO;Q!xO;Q!xO;Q!xO;Q!xO;Q!xO;Q!xO;Q!xO;Q!xO;Q!xO8Q!xOD!si-R!vB;R!vB;R!vB;R!vB;R!vB;R!vB;R!vB;R!vB;R!vB;R!vB8R!vB@!{iG!%@&%3!%@&;3!s'$S!t<$!{iTX!{iQT!x4;U!x4;U!x4;U!x4;U!x4;U!x4;U!x4;U!x4;U!x4;U!x48U!x4B!sg-V!v#;V!v#;V!v#;V!v#;V!v#;V!v#;V!v#;V!v#;V!v#8V!v#>!{3G!%CW%3!%CW;3Xp+03W!t:$!{3T\!{3QX!wq;Y!wq;Y!wq;Y!wq;Y!wq;Y!wq;Y!wq;Y!wq;Y!wq8Y!wq@!se-Z!ud;Z!ud;Z!ud;Z!ud;Z!ud;Z!ud;Z!ud;Z!ud8Z!ud<!zUG^!zU&\!zU<\p+03[!t8$!zUT`!zUQ\!wV;]!wV;]!wV;]!wV;]!wV;]!wV;]!wV;]!wV8]!wV>!sc-^!uI;^!uI;^!uI;^!uI;^!uI;^!uI;^!uI8^!uI:!ywGb!yw&`!yw<`p+03_!t6$!ywTd!ywQ`!w;;a!w;;a!w;;a!w;;a!w;;a!w;;a!w;8a!w;<!sa-b!u-;b!u-;b!u-;b!u-;b!u-;b!u-8b!u-8!yAGf!yA&d!yA<dp+03c!t4$!yATh!yAQd!vx;e!vx;e!vx;e!vx;e!vx;e!vx8e!vx:!s_-f!tk;f!tk;f!tk;f!tk;f!tk8f!tk6!xcGj!xc&h!xc<hp+03g!t2$!xcTl!xcQh!v];i!v];i!v];i!v];i!v]8i!v]8!s]-j!tP;j!tP;j!tP;j!tP8j!tP4!x,Gn!x,&l!x,<lp+03k!t0$!x,S40!x,Ql!vB;m!vB;m!vB;m!vB8m!vB6!s[-n!t5;n!t5;n!t58n!t52!wOF42!wO%40!wO;40p+03o!t-$!wOT4!wOP40!v#:41!v#:41!v#741!v#4!sY-2!sr;2!sr82!sr0!vqG6!vq&4!vq<4p+043!t+$!vqT8!vqQ4!ud;5!ud85!ud2!sW-6!sW86!sW-!v;G:!v;&8!v;<8p+047!t&$!v;T<!v;Q8!uI89!uI-g025@p!%P0R!%OS'HO<g026[!s\'O2g0284!s5'f0O!%8+%p,1S!sC$9N!sC+!'$~'g02:hS5?!$;e$MO2S5@Q23O3g02;H!sV+2!ss'!$Nr'!sx$<e!sH+3!sx'Q5?!$O?+!sx%A!sx'>B!sV+4!sx,w!sx-?]!sH+5O3Q3Gg02A9!v'&3HWF!yP%22!$<~+4yO1O1S5!'5r02Q22!s5,!$=T0!s%'5B!$>7&S5C!s,%D!$L\$g02BN!tD;3O!'+N-2!u=$!'Fp+bQ1cQ4}O2S5!%XK%2Cc!xU^Q4Yg02EAS5Fg02ElS5GQ4YQ4[!tH%1L!$?q%H!w3&Ig02FDS5Jg02FiS5K!wZ$GQ3WQ25g02GHS5LQ4YQ5Hg02GjS5M!sH$HO2S5NQ4[Q1MQ!s:%!sw%O!z#$HDQ3YO1S5P!%[+%3ZO2S5Qg02HiS5R!$C}'5S!sG&4uO2S5T!%[[&!sB$U!sB'{O2!|X+000S5Vg02IZS5W!yS3XQ!%qJ$23!s7&Y!s4&5AO2S5Z!sm1[Q5W!{2-\Q3BQ!sX,@O2S5]!sX1^g02JKS5_Q1cQ1dO2S5`!zX&1cO2S5a!tL'd!xZ&!uC'b!si'c!s/'d!sQ'!s_$eg02K3S5fg02KOS5g!t0%f1O3pB0000i252HapB0125S5hQ5eQ5fQ5U!#3j,5S5iQ!tj%3>O2S5jQ!t_+3>!t_+3?!vn'S5k!s/'l!sw'!tG$3>!tG,!tA'm!sH&!sv&?!w[-!sF$nQ5R!$FG+o!ve'4O2S5pQ!x<+58!x<3q!u&'mO2S5r!u&-m!u&,n!u&,s!s/'t!u&1m!u&5u!u&1n!u&3vQ5R!xp%!u'$w!xp$!tx'1f!tx3xQ5R!$QF'5y!z^'!xv$z!s_,4!s_4{!s_$!$Pe%5|!sN'jO2S5}!s_-l!s_3~!v:&4}O2S60!v:,4}!v:+5E!v:+6!&$O%S62!v:04}!v:463!v:0!sk,!v:&64!tI&26O2S65!tI,26!tI+27!tI,6!s/'7!tI026!tI58!tI0!sk,!tI'9Q5R!'\~'6:!wV'oO2S6;!wg-t!vM26<f2Q5Mg02L3S6=g02LYS6>Q!|t&O2Q5aeS6?O1S6@Q66f5Q!s3%AQ61f;!s3&BQ5sf?!s3&CQ5kfB!s3&DQ5cQ2kg02M:S6EO1g02MfS6FQ!s3&NFS6GQ1C!s3%dS6H!s3'OBS6Ig02OfS6J!s;'PQS6Kg02Q0S6LQ6Lg02QPS6Mg02R0S6N!#<b$R[S6O!#6u'6Pg02S>S6QQ!s<%1MO2S6RO4g02SeS6SO7g02TEQ!t6&Q6!sG$Tg02Tgf0!v@$Q2hg02UYS6UO2S6VQ1I!s9%V9f0f2O2Q6UO3dg02VeQ1CQ23f1O3O4S6Wi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5If0i297__arith!s<$9i2:8__sat143!s8$:i2;!s8'1!s8$;i2<!s8&38!s8$<i2=!s8'!s\%=i2>!s8'!s\%>i2?!s8&29!s8$?i2@!sJ'0!s8$@!sP'A!s>'2!s8$A!sz'B!s>'4!s8$Bi2C!s8'5!s8$Ci2D!s8'6!s8$Di2E!s8'7!s8$E!u&'F!s>'!t^%Fi2G!u`'!t^%G!uf'H!s>'!t^%H!s+$:i2I!s>'!t^%Ii2J!s8'!t^%Ji2K!s8'!t^%Ki2L4cstr!s4$LO4O>Q2u!#?:$g02WDS6X!$iQ$g02WaS6Yg02X=S6Z!s<%O2S6[!#?4$X]Q3p!#?n$2sp!#?s0O6g02YoS6\!$jF%23Q2!y>$]O4S6^O3g02ZOS6_!sF&6^O3!&6C%!%q[$!#=V%g02ZlS6`Q1<f0O2S6a!#3j$6aQ3SO2O2S6bp+02^f1f2f1f0O2O2i2M2HxpB012M!s+$2Q1=Q6b!&7D-4F!&7D0!sQ$1122g02[VS6!#BL_30!&vA'5FQ5G!s7-!#>=+!#D3$O2S6dQ5JQ!#BB0Q5L!s[$3!#A|%23O2S6e!s}+!#Dq&!#BB%!sr,fO<Q5PQ5QQ5SQ5VQ5XQ5[Q5\Q5^Q5`Q5dQ5hQ5iQ5jQ5lQ5mQ5nQ5oQ5qQ5rQ5tQ5uQ5vQ5wQ5xQ5yQ5{Q5|Q5~Q60Q62Q63Q64Q65Q67Q68Q69Q6:Q6<Q6@Q66Q6AQ61Q6BQ5sQ6CQ5kQ!#5p&Q6EO1Q!#5f%Q!#5a%Q!#5\%Q6I!#4B+KQ6L!s%$MQ6N!y0$O!uv,gQ!#54+!ui,hO4Q6SO7Q6TQ6W!{?$!{S%!}#%8Q6df!|`%!|x%:!|f%!}>%!s+$=!s+$>!s+$?!s+$@!s8-A!sJ-B!s+$C!s+$D!s+$E!sn-F!s+$G!t--!}b&!s+$I!s+$J!s+$K!s+$LO4!y7&!xF'2~Q4[O1S6i!#Hh+3O1Q1iO2S6j!y?9!y'36fQ6iQ1i!y4'!sb$k!y/~!y/~!y/>h!x|-!uY$l!xwDj!xw~!xwbO@g02]4S6mQ6YQ6[Q30g02^A!#6c>S6nQ!#6P$o!s[&!xy'!s?+pO2Q!#4{c4Y!#4v+4Y!#E7+HO2S6q!#4l>6e!#P4$Q5N!z>~!z>~!z>>!#4<$P!z3Dq!#4+~!#4+g4YQ!#3w&5H!|[&r!xE9!x<'!#3h%!#3]~!#3]~!#3]=P!xE$!#3RDr!xE~!xEbS6sO@Q6mQ!~v+4Y!~q,t!~qd!#3l&!~v+!s7,!#:U0!#3$$u!#:UK!#32~!#32~!#32Ch!#32Iu!#32~!#32a!yk+pQ!yZ$3qQ!&5UP4M!#j{%K!#j{;Kp+04Jp+04I!#j{SO!#j{G!&5US4Q!u+&O!u+<Op+04N!uX$!u+TS!u+I!&5UR4U!u+&S!u+<Sp+04R!uX$!u+TW!u+I!&5UR4Y!u+&W!u+<Wp+04V!uX$!u+T[!u+I!&5UR4]!u+&[!u+<[p+04Z!uX$!u+T_!u+I!&5UR4a!u+&_!u+<_p+04^!uX$!u+Tc!u+I!&5UR4e!u+&c!u+<cp+04b!uX$!u+Tg!u+I|Q3}g02_!x@$!#tn'p+04dp+04B!#wU-eQ1oQ4[Q24!sF$!&fN$2a;p+04f!sa/ep+04C!sa/f!%3:&!#R]$v!sm$!#v:&5g02bUQ1CQ6vQ1C!u@$?Q6F!'v#$6wO1S6xg02c1S6y!sw&hQ1Pf0O1Q4[O4g02d7S6zQ6wg02dYS6{!t/02O2S6|O3i2N1z!ut$Nf0p,1Sg02eVS6}p!+JY$6Q1IQ6xQ!t4+gQ!+Ju&!t6$Q6|O3g02f7S6~g02fXS70g02gfS71!tg'g02i2S72p+04jg02j<S73Q1CQ2jQ1C!u{%j!u]$|!s9'!&N3%!s=%!#rO'!sC%!v[$!s@&!w>$g!%E?$1CO!+3V,!te$jYS74!s0$kfS75g02loS76O4S77O3S78g02n9S79g02oGS7:g030US7;g031cS7<!%EI5!s%V6iO1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7Tg0331S7UQ1nO1O2S7V!#tq$7WQ1!#P`+7UQ23O1O4S7XQ2jQ70g034?S7YQ2mg035MS7Z!sL'!sT/[!sT%Q79Q7TQ1nQ4[Q!vS5!tZ%\O1S7]O1S7^O1S7_O1S7`O1S7aO4S7b!sp'YQ2mQ7Zg036?S7cQ7<Q!sR%d!tG+2S7eQ7cQ7;Q7aQ7!uF$fQ7aO2S7gO4S7h!ss'[!uD+7MS7ig038[S7jQ7:!t~$!s`$kQ1!%>V$1Q!+P=%7lO3S7mQ7jQ7T!#`^&2Q4b!sD%nO3S7oO2S7p!uu-k!vo:q!sJ'i!sv$<Q!v#%rQ51Q4pO3S7sQ!st%t!st-!sE%[!uY$T!su$c!uo%uO4S7v!uV2!wF&23!wF&!w$%wO4S7xQ2kQ70O1O3S7yO3S7zO3S7{O3S7|O3S7}O3S7~O3S80O3S81O3S82O3S83g039gS84!}}'!}_$3CQ1op+026!#I<~!#I<Vp-0!~q$!#IB0g03;CS85Q1Cf1O2S86!#IL&g03;aS87!#IQ6g03<ES88!#Im8!#V8@g03<iS89g03=PS8:Q1CQ13O2S8;!#JA%S8<g03>3S8=!sp7f3O6S8>O7S8?Q2yQ6LO1Q8<O8!#Jy:i2O4__x1pB012Oi2P4__p!s4%PS8@!v7'!+QN&0O2S8A!v+%B!s:&!s3$C!#;a,O!s+$PS8Df0Q3Ep,1Sp+03PO!#q<$9i2Q!#n<%6!tT%Qi2R!s8'!#n`$Ri2S!s8'!#oD$Si2T!s8&5!s\%Ti2U!s8'!s\%Ui2V!s8'!t:%Vi2W!s8'!#ot$W!sP'X!s>'!v-%X!sz'Y!s>'!#sL$Yi2Z!s8'!#N<$Zi2[!tj'!#NT$[i2\!s8'!#s^$\!u&']!s>'!t^%]i2^!s8'!t^%^!uf'_!s>'!t^%_!s+$Qi2`!s>'!t^%`i2a!s8'!t^%ai2b!s8&7!t^%b!s+$LS8E!#_A~!#_A~!#_A?OQ1CQ3CO2S8F!#S@B!$+=%CO2!#SH/Q!w<%!wl%!s+$T!s+$U!s+$V!s+$W!s8-X!sJ-Y!s+$Z!s+$[!s+$\!sn-]!s+$^!t--!x8&!s+$`!s+$a!s+$!wl+G!wl7_!&fE&yO1S8HO2!$&/+!s4$!#s4%bQ1c!s7$S8I!$$l0!$&4/8H!$&42!$&1/!sb0!sC$!y;~Q6<p-0!s%%Q!#xU%!#6w3>WS8JQ1CQ!s+%!y=&f2!s6&!#7;$2O2S8Kf2!sE'O4O4f!yj+O4!yl+!#7P;?5S8L!z08!#7g9!#6u94O6S8!#8,@g03?YS8!{/$8;Q8FO3S8OQ89!#nj&[O2S8!#[Q&O7!tPR5O6S8Q!|NA!t=$g03@<S8RQ!#vC'1cO2S8SQ10Q3lO1O3S8T!tU+O7!#9>+7!vHO!#wdE1!&mh:!s%;1!s%Q!$Ao$!s$_S8UO2S8V!vV&_S8W!vg$!#=0$qO2!#4<&pO2S8XO3S8Y!#=@'Z!wr;6O6S8[!vx-!w|EQ!ww%!wl%1y!%j5%!wi$8!#=t<!#=l&c4__x!#Q`$c!#=r$i2d4__p!s:%di2e4__p3!s4$e!}T2g03ABS8\Q21f!'2:%f0!#6~%]!zu$O2Q21f3Q22Q8]Q3n!#Rw$!#>t%8UQ1wf2!vA$O2f5O!sj'2!sj$Q!#4f2!#?%,c!#?/$!s+$d!s+$ef0Q3o!s}%p!'9'$8^Q3B!#u]&Sp!&7m%31O!uz%!#8>$!#7x~!#7x,i2f!#<x&!#>F$fi2g!s8'!#@V$g!s+$LS8_!#=2~!#=2W!#7/4Q!#Fq+!~EX8;!zy$!s2'!~T&nO2S8`O3S8a!|:+b!soBaQ6QQ8O!#5t+!{X@Q!#F2&f0!zl%!tB%cO2S8dQ25Q8cQ8]!#Z\$112O!#Wf$O!wz%!#>`~!#>`WO:Q2JQ6wQ6wQ21!#YL2iQ1v!#PK&O4Q6zQ6w!#Hv$e!$SO+3A\S8ff0O1Q23O3S8gO2i2h2bs!vO$hO2e!t2BPQ1`g03BYS8hQ!#Z-$kQ!#Z%ag!#Z%/h!#Z%8Q74O3Q75Q76O4S8iQ7WO2!#3}$1!un-!ud,Q!u_&8hQ8i!#UO+O3S8j!#`=%!uf$!#\S+Q77Q7XO4eQ6~Q70Q78Q7[Q82Q6e!sy'!sJ%!#VC'8kQ8kO3!sk4[O4eS8l!sn-bQ81g03CcS8m!#_T+!#a0,gO1!s0,f2g03E7S8nQ!#]9/!#`V%!vI-f0O!#7U$N!#3N~!#3Nu!#37Ag03EUS8oQ!#RQ'!~IAS8p!v<+f0!v4%1!s>$qf0!vM%5@O1!~:~!~:`Q5?!xU/bQ1cQ2@Q1MQ3W!$7Y$8rO2S8sO2S8tO2g03F<S8u!s[-8tQ5F!#TQ'!s?,O2S8vQ25!sQ0O2S8w!#=2$!sC3!tK/1MO2S8xO2S8yO2S8z!tH%_S8{Q8vQ8w!s+$zg03GHS8|!s4$vQ5Mp-0Q8vO2O3Q5JQ!#IS%5!wa$!wu$!#~D$!#?<%GnS8}Q25!$B>%1i2i1y!sM$i!sS%S8~!|37!$@J&!u_,Q8tQ8yg03HLS9!#Js&!s%0b!tR/!s1:b!sS&!t,$g03I2S91!t|+IUS92Q1b!t|&4O2i2j1m!sc$ji2k1n!s1$kQ1cQ1c!$;j&cO2Q8sQ8xQ!tf82@!tfE!sJ$!tf+Q!ta'Q92Q2@!t\,!tW%!tR'MQ1MQ5OQ8rQ1Mg03J9!$&H%!s%%3WQ3W!t>:5K!t8&3Wf0O1!t$&2!$_d&OO<S93OBOBS94O<O!#`[~!#`[4!#Rv$!zX$9!$Uz,8x!#Rq'8y!#D~&S9!$Uz&9!$Uz08x!$Uz39!$Uz0!sk,!#Ro$S9!#5Q,9!#5Q$6f8!$TV$9:Q61f>!s3&;Q5sQ6DQ5kfE!s9&<!#B<E!#MrO8<!#BVC6Q!#JQ0W!#JQ,S9=!#O=-!t2i<O3S9>!#C#'S9?!#K^B!v1$1Q8AQ25f0Q27O2S9@!#4K%C!~w$!#4C%51O2S9AO2O2S9B!#JF-!#82'CO1p+057O!#H5$9!#6i,Q!#7;,!#7_$!#8=~!#8=>!$Wl$!#Iy%O4O3O6O8!#BWE!#@Z&TO2S9!#Gh$!#vC&!#A-;aO2O3!#@~=b!#@~0hQ80Q8nQ2hQ2mQ2h!#?V&h!~y$!$mr+3!&'019D!sJ%Q5<Q1`!#@-+!#7B$2S9E!s:,O2S9F!sq<O3i2l1b!u#$l!tY73Q9D!#A'%l!#3{&!$`F$MO2S9GQ6;!$jn+!,>`%M!#I[%!#Pm'S9HQ!$m$%!s\$IQ5T!s\0!s@&!s\3J!#510!#4}-!#4w-!$ha$!t$$KQ5p!t$0!s@&!t$3L!$g;'!s]$M!$m,/!,Cl$!sA&N!sa3O!$gG&!sE$PQ5z!uA1d!t?8Q!$gD&!s\$RQ5}!s\1j!s\8S!#7::f1!#5=%TQ66f4!s3&U!#DJ+9;Q5k!#fxc8oQ6g!#fmB!y@+23O3S9V!#fs/!}^%!}p%!~B%!si%!~`~!~`$LQ9Ve!|-0g!|-%fO2S9W!#C8/9Xg03J^S9YQ1IQ2hQ9XQ2mO3!we$!|V'Q9!$j\'!s>,gO1Q9WO2!s^'F!s^$!sL%g03K9S9ZQ!t<1!|S&9GQ9HQ9IQ!{KJ9KQ9LQ9MQ9OQ9PQ9QQ9RQ!y6=Q!y/$Q!y$4!#f};!#fb&K!#fJ-S9[!#;sY!yoD9!#`^&!,MV%2S9\!z#'8M!#`5K!#X:09\!#`0,!#;N@!s+$!#_~%!v3-1Q8Cf2O2Q22f1Q1`f1f2!}M0!#^e1f0Q25p+05<!#<9%]!s3&4p+05=!#;f$0O!#s}$!{x~!{xGO4!$2=$!}c&hQ1CQ9X!#9\=^O3eQ5<!|D$!$4e$9_Q!|3,_!|3,3!#9p%!|--3!|{&!sT&!sm%g!sm$!|3-Q9Z!t,,!|%~!|%FQ8@Q8Df0Q!x2&!x$%!#|,%!v~-!x$~!x$G!w}%_!w}<Q9^O3S9`eQ9`!#Y@1eO2!s1'gO2!#Y@5h!#Z,27~Q!#YO/pQ7}Q8n!#\i&1CQ8\!#h$$Q1fQ7lO2S9af0!#h=&!sK$7nO2S9bQ1gO2S9c!#AT%Ng03KYS9!+pp$1eO2S9e!$lC&CQ1e!#9D%fO1S9g!s<%!sQ%`Q2@Q1eQ1fO2Q!%3o&!sf$h!$>,+S9ig03L:S9j!sG-kQ5b!#Tc+9h!#L-$9h!sE$!#L0+lg03LaS9m!sa-nQ25!td&2S9o!sl$!s7$!sl%2Q9h!sB$!sl,pg03MHS9q!sl-rQ9f!uX'!{Z$!t}+sg03MnS9t!sT-u!sT,9hp,1S!sU,vQ1f!s>%!s+$d!%/K19w!vi-M!vi&xO1S9y!y^'!sV+`!#V}&a!sk3zO2Q5A!vs/{Q9j!sL3|!#{]&!s4$}Q21Q5ZQ25Q5A!#@b/S9~Q9m!sd2:0!ve$!tq$2S:1!vv'M!tG$Q22Q!%8;$!sl,:2Q9q!sl33Q9!ue'9z!vv/:4Q9t!sT35!sT,5A!$AZ+!sZ+6Q9z!sC&!v{$!#D<+:7Q!v`'!zK/MQ9NO2Q5@!vJ-:8Q!z:'!s`$9Q!v:&]!v:$@!v:1::Q!z,'!sT$;Q!v&0@!v&&@!v&2<Q!yu'!s\$=!u}-N!u}0>Q!yp'!sO$?!ux-@!yp0:@Q9N!s>%Q1Cf5Q5MQ6=Q!%&?%!u%$Q9}eS:AO1S:B!#PZ-!sD%S:Cf=Q!sE%D!|{+f8!|z$f8!sL+EfE!t&1!}9$Q5beS:FO1S:G!sc,!uu$5f@!sK&S:H!#KQ&!#X<:!#8m,!#8U9!#vo'!s%/Q!#[t41CQ2jQ6Eg03NTS:Ig03O@S:J!#]7$OiS:KQ1CQ7=O2S:LQ!s?'PRS:!#]i%Q;!s-&\!#@y&:NQ!s\%4[O2S:OO3!s^+R:S:P!s1&cS:Q!wQ$0O2S:R!sZ'WO2S:SO3Q!sO$Q!sJ%!xF%T!sJ&!$z?'S:UO3S:V!$GH&3SLS:!sg$X!uM+T8S:Y!tO%Q!u&$Q!tn+7>O2!tk'!s9&6iO2S:Z!s:'O!sY34YO2S:[O3S:\!#mc%:I!sT'!u#%!tt'30O2O3S:]!t/07?O2!s704ZO2S:^!sj1!v++XO2S:_O3Q!u['O3Q:W!y=%`!uZ%Q!s/,X!s/4!sJ8!#GB$!#ox-!s~$!#GR1!s+55Q1Cf4O2S:af7!s5&5O2S:bO4f7!$/~1!sG'7O2S:cO4O4!$09+!sO86O2S:d!sp$!$0K0!sU4!t\-3O2S:e!sY1!$0tC!$13<TdS:f!#IiUR!#PZ/O6S:g!#IYH9\Q8o!#IY$g03UHS:h!sw':Q1CQ3PO2S:iO3!#Jo&SO2S:j!#J#-!$/rv!#L1,5!w^$k!#`v&:l!saA:k!#a^3!,s:&O3S:m!#|]+!u-C!s=9!weW:m!we4n!weTQ!w`%:mQ8;O3S:oQ:kO3S:p!wPML!u1U8!tU+FO3S:q!#Pi,9O2S:r!#We'!slE:r!$2y&RO2S:sO3S:tQ89Q!#QR'!w\E!w-Aj!#YI0!v-Y!$9[P9O6S:u!tfB!u\$!$:g'S:v!$:j<!vfAVQ89Q!w;,!tb::O6S:w!{KH!uyg;O6S:x!uyBq!uy0!uv`!#Wq,!t_9<O6S:y!uv~!uv1=O6S:z!{hG!$;q-2_O2S:{Q8XO3S:|!s-$!vBm:|!z'+}!u-;>O6S:~!$@^]!t%=?O6!s|/!#4#[!$5x'7lO2O3S;0!xo1!#4jH!si&nO2S;1O3S;2!#]n/8PO3S;!#:p'7O8!s$3!#^'Fi2m4__x!#l;$mi2n4__x4!s4$ni2o4__x5!s4$oi2p4__x6!s4$pi2q4__x7!s4$q!#^q%B012d!s+$ei2r4__p!sp%ri2s4__p!sp%si2t4__p!sp%ti2u4__p!sp%u!#HPM9xg03UkS;!'1%&;5!#L,$f2!#NB'f7!$@8$!#\I'!#J]'!%QB$f6!#K&&9fQ!so,!#YO%f4!#VX'f3O2S;7f8!sr-!#X5&f4!$A{$;8!s|%!s:$6!#8~$;9f4!t-$!sw%8Q23O3!s`$1f<!sQ&8!sQ$!$B_+Q22Q8Uf8O2f=!s9$!sU%?!sU&7!$BM$!sU37O2f@!sU-!+T1%Q1wf9!$FU$;:!s-$!s`3Q;:O2fCO!$Cp2:!$Cp&E!sz&!tL$9!{;$f:!u_+:!za$!sA%1[O2S;;O!#nr1!s+P!#d{0m!s+$n!s+$o!s+$p!s+$q!#eA$!s+$!$E$%!s+$!,xW$s!s+$t!s+$u!$E@'1`Q!+9T%Q3n!u6%23Q3sO2S;!wR$3D!s?%!+We$3S!s4&Nf@fMf!%h?+!$Ez'fNfEf<fSftp+01@p+02cp+037p!'1P&?O!%&a$9i2v7!$Dm%!s7$vi2w!s7&!$[U$wi2x!s7&!#b7$xi2y!s7%2!#pJ$yi2z!s7&!$5Z$zi2{!s7&!#|Z${i2|!s7&!#c%$|i2}!s7&!#h<$}i2~!s7&!$_P$~i30!s7&6pB2!%RI&Li312H!s2$31i322H!sU$32i333H1!s?%3i342r!tZ$34i352q!s2%5i363H1!tQ$36i373H1!to$37i383H1!sM%8!sk'92H!ui$39i3:2r!t'%:i3;2q!s2%;i3<2H!sV%<i3=2H!vc$3=i3>2H!u-%>!tn'?2H!ub$3!%/e$0i3@1q!s7$@i3A2H!te%Ai3B2H!td%Bi3C2H!tc%C!s+$1i3D1H!s1$D!{a&9ap,1SO2Q9cO2eQ6vQ!$uv,!#cw'!#dx%kO2S;=!|8$!s<-TO2S;>!#]l$;?!|O'Q;>!#83%@!s4$=!}V&!#~h5p!#ea0qQ7|Q!$ka3p!$MS%6Q8EQ8GQ!$Kf~!$Kf~!$KfV!$j{';A!sVD!$KMYf0O2S;B!#]t$!$KA~!$KA~!$KA5h!$HQ28gO!$-2,!$/ALk!$IK;!$I+?q!{B1tQ7{!#mk64q!#m`&9bQ52O2S;C!#mT&!{N~!{N:!#|$<!#{kE!#E5\W!{Y'XO3S;D!s-&E!#E;M!#LG$;D!#QxK!#IJ\!t3+!#}Y0!uuf!$W+%{!#H2$F!s6&4p!s6%G!v,N!#H%-!so+5!$Pz$;H!#H1/!$#$V!#uf+wf0!#Bj%I!s-&Jf!+k/'f1!#Dv%KQ;I!#Bm31!#Bm&3!#Bm,!$_x$1{O2S;L!uq$!sE$!su%3!#Bx&Q;L!uD%!#Bv4!$$I43op!%VM&ff!'c:$!#>i$!$_g~!$_g3!s+$L!~S+!#<j%;C!#<jDrO2S;M!v&$Q!#<T&!#<I%M!u|+!#4,3t!#4,0vQ7zQ!$U>,!&;f&Q2dfk!#4F$Q2d!xM$!#v8$d!$Tu~!$Tu~!$TuA!#R-02c!{y%NQ8oQ;N!|j+!#<&B!#yk%`f0!si$S;OQ;OO3!#<#~!#<#jQ5?Q2dQ8tO2Q8u!s1%!$TU0dO2S;PQ25!sN'S;Q!}r%!s<,yO2S;RO2Q8{Q;PQ;Q!s+$RQ8|!s/$P!$Sx%;P!$SxA8~!zC%!$S@&d!$S9&Q!$O%~!$O%995Q97Q98Q!$Mj6Q9:Q61Q!$M\,Q!$MU~!$MU9!$q$4XO1O3S;S!#DX'TO7S;U!$M[B!t5@!#lg$!{v-!#9b?NQ6QQ!$Mw,!$MtM!$qM$?O2S;VO2S;W!zE,1`f1!|k&XO!yB$;XQ!$N$$!#8;-!|{%p+03SO!$Mw~!$Mw~!$MwFrO2!#8;$!$MtBu!$MtAv!$4m3y!$4m0!%;c'!#F,0!ty>jQ1Pf1!th=!$,S+!tf,!#9Q%!#:1+!t6$!%H\,!s/+f0!#:>&!$-_'!#:D'!sI+!#:J~!#:J_8pQ!$fn$!uz'!#8e~!#8eb!w#'!#8k'!s7,!#8q%3NQ25!sO1S;Y!#8l$!sB3yO2S;Z!#8r$3NQ;Y!s+$ZQ8|Q3NQ3N!#8r%3N!#8rE!y'3!#8~&!vt'!#9+~!#9+~!#9+~!#9++!#A'&:s!#oC$!#8|,!%'s-!$^WO2!%&L%R!,7G%S;\O2Q!$^B4!#bB&+0!&@x$!#7H~!#7Hu!#Hj0!#7VE9!&'B$!#7NCw!#7NAxO4eg03VHS;]!#7A$O2O6!s$7g03ViS;^!se/!%Lp%XQ83O3O4S;_eQ;_g03X6!s?$!t:'iQ8iO3!sU'xQ!%MY2!%Mk'!%NF'!%Ny'p!sS4!%Pp'b!sA4X!#9K&!$352!s$%S;`f0O4Q!u;+iQ8iQ;`O4S;aeQ;ag03YJS;b!vi$=!%]R%l!-e$&MQ1NO3O2S;cQ!-}w,!wk%!sU5T!sU+dQ1\O3S;e!sR<_!sR+fQ1hO3S;g!sR<i!sR+hQ1pO3S;i!sR<s!sR+jQ1vO3S;k!sR<c!sR+lQ1}O3S;m!sR52^O2S;nQ1Pp!$cZ%3S;oQ5fO2S;pO2S;qO2S;rO2S;sO2S;tO2p+04dQ;bQ;eQ;tp+04c!s4$gQ;sp+04b!s4$iQ;rp+04a!s4$kQ;qp+04`!s4$mQ;pp+04_!s4$oQ5fp+04^Q1N!$6A$!s$'!t~,!wi$Q!%'1'l!%'1b!s@+4p+04i!%'1F;uQ7TO2!y:1;d!tf&;uQ7UQ1[O1S;v!sL4f!sL-;Q7kQ;vO2S;w!sO4h!sO-V!sD4j!sm1W!sm&x!sO4l!sO-r!sD4n!sD-d!sD&5f!#Ui$!s$'S;yeQ;yeg03YeQ;u!yE&jQ6Z!$8}$[3S;zO2S;{Q!&?e$;zQ1MQ7TO4Q2jQ!s=0TQ;v!s=6_Q;w!s=6iQ7V!s=6sQ;x!s=6cQ7r!s=520Q7dO4Q2kQ;{!#3F2S;|O3S;}eQ;}Q;!,7l$BQ25!#F3$!%BcR!s%~!s%&5DO!%BvB;~!sIC!s$CS<0O1S<1O2S<!#_[&!#Ml'|O2S<3Q25Q1|Q!sJ%4O2S<5!sM&3i!v]$!}'&5HO2S<6O2S<7!sG'!#Cl0!si%8O2S<9!t8/!}C%2S<:!$a2$4iQ1LQ;~O1S<;O2S<<O2S<=!tk0!}y%jO!sy$>Q!%+2'jO1Q!s[%?O2S<@!#5'$<AO2S<BO2S<CO2S<DO2Q;bQ3BQ<2!#I}~!#I}X!$^u%!%[{+S!$^t/!#J$~!#J$S!vZ~!vZV!%cI8!#GT]>Q;TO7S<E!$j]K!%Z:'!{T%!%Z:&S<G!#j^G!#jX&21f1Q;VO2S<H!%#'$!sv%I!#i43Pf0Q3B!yA~!yAiO4Q;bQ<5Q<D!s/$3Q<4!yU~!yU~!yUM!yBAX!#}M/Q8>O7S<J!z#I!#_\%!yt'!yqRQ22Q3pf0O!,0j$<K!#8@&wf1!#p_$<LO2!z$9@!+:-'W!#4D~!#4D~!#4D~!#4D~!#4D,!$+?E!#Tg'O7S<M!ymI;FQ6QQ<!ymZf!$+T$!,b#&<NQ25Q<LQ<1!yc:!zE$!yf$O2S<O!yp~!ypj!#4s%7Q<CQ;bQ3iQ<6!#>~~!#>~`k!&E?'+038!}d~!}d~!}d~!}d~!}dU!$Xu%jO2!$,m4!#?YFP!}ibj!$&R$5f!&Jv$!#8J8i!yg~!ygm!}[&9Q<B!}[$NQ<8!}[~!}[bT!#c}1!#I`~!#I`~!#I`~!#I`~!#I`,!#iV-!#H}W\O2Q!#Hp:N!xV~!xVn!|K&=Q<A!s/$:Q<<!|K~!|Ka!%88$B!'$[$+05Bp+056!|Q~!|Q~!|Q~!|Q~!|Q2!%SY/!#S0L;!#;<+!}'HS<!}-0!%S5$5f!#[@$!}55S<Qf!%;J+5B!yC~!yCl!}>&@Q5f!s/$>Q<?!}>~!}>c!%V~+!}C$!%W52!}H~!}H~!}H~!}H9Q<PQ!zj,!vc,!vo~!voqO4!#r+1!#f2-g03\AS<R!#r+%m!#r+bi!#r+/j!#r+F<SQ7SO2S<T!$85$<TQ<1O!#io2<RQ<SQ7\O2S<U!sO&U!sO>]O2S<V!sO&VQ5H!sO;^O2S<W!sO&W!sx>_O2S<!$:%%<X!#5w$!sO8`O2S<!&m-%<Y!sO'!#r50S<ZeQ<Zeg03]KQ<S!#r-%5KQ1CO2S<[Q6\!%j6%7SQ<1O4S<\Q2jQ!s@0\!s@&]!s@4]Q5HO4S<^!s@4^!sZ&_!s@4_Q<;O4S<`!s@4`!s@&aQ2kQ<[O1S<b!#q}/<cO2S<deQ<dQ1NQ5feQ5feg03^Z!yp&n!ypcj!yp0k!ypFQ<bO2S<eeQ<eQ;bg03_iS<f!$$0%m!tg&o!tgck!tg0l!{YHgQ6\g03a7S<hQ2hQ7jQ!&V{$7lO3S<iQ2mO4S<jO4S<kQ21Q!u,-!sc$Q!s^&o!sP&lO4S<m!sP?m!sP&nO4S<o!sP?s!sP&pO4S<q!sP?j!&X/%7nO3S<rQ6UO4S<sO4S<t!#rC%uO2S<vO2S<w!#r>$!#c\%uO!$gU&1t!$g~$9AO2S<x!#8N6!#8H-!#8Z$!#8N~!#8N&fC!%ah$<y!#Bw$p!$w_-!%[`9!s+4:ef3!%9L+!s2<!%:=23!%\Y+3!%:30S<z!%:6X!#i3F!%2@%{Q8`O3S<{!#i~&!%2,^!t$%!%7Y'!sr,<O8S<|!%9q~!%0q,Q!$aIx!t6&!vG'S<}Q!&A6L!#mG%!&@~-S<~!$_yM!%}z$!%$6&!z`3!$M]+1nO2S=0O2S=1!'O\'f!%M9+=!%]&'!#:i%f3O2S=3f4!#;$$=!%#E%!sx'3!$r1%!$_b-S=4!${9?!$zy%f0Q3E!#YX/,1SQ1tf6p+03Ap+03UO!$y8$9!#@`,!#Eq~!#EqL9d!'SS'=5Q!%Yh&!s:$!%Yg'tO2Q5?!sN,6!%RM,=7Q9j!sA,8!%Y`/=!'Ud%=6!%Y`0=9Q9m!s[,:Q!%YO-!s[%2Q=6!%RS0=;Q9q!s[,<!%YI,t!%RR-==Q9t!sN,>!sN,=6Q1o!sN,?Q1t!s='CQ9wQ9{Q9|Q9~Q:0Q:2Q:3Q:4Q:5Q!%Uo1:7Q:8Q:9Q::Q:;Q:<Q:=Q:>Q:?Q!%SL0Q:BQ:CQ:DQ:EQ:GQ!%QuO!&&[$51O2S=@!&&[+5!'J\+9A!v:,!0@M&=B!&&[/51!&&[3=C!&&[/!sk,!{3$5S=D!#9Q:!%1n7!}V0!}\&!%Me$!%Oc'!%O$'\!%OE0VO2S=EQ:]!#?6%:WO2S=F!sf&!s/]!%O'8S=G!#:xDaf5!#:`,!s21!%N`62Q:b!sO1!#;?55!#;~+5!#;?1=H!#XSY:l!%;#:7O6S=IO7S=J!#8lC!s=9!%IyJ<{Q8oQ!%I]~!%I]'8Y!$v?$=K!#;J0!sa@!%F[%Y!#oP4!tnQ!#\v:!wF98O6S=LQ!%Gp>!%HdI!&ZvO!u1P:w!w;G:{!%Mr$=MQ!%D+H!%H9B!so&!uN~y!tOBK!u@Kz!soH!&_`e8ZQ:~!#B<J!%E;%>!#B<,!s$%S=N!${?O!#BD$!&A;$o!#BP/B012e!s+$r!s+$!&Q&$t!s+$ui3E4__p!sv$3E!#8^K!#B`&4!%C/$S=OQ!%B]&!%B9$1!${J%!%Be$2O2f6O2S=PO!%Be2Q1wf3!$}+$=Q!s-$!&]:,5!$ZX$=QO!%AX+9Q22Q;9!&^8,:!s8&!&^8'!%C/06!$}v$=R!sY-=Q22Q=R!sY3?!tb,6!%?Y%!tg$S!sa-@!sa$S!&_N87!$~m&B!u:+7!#PG+!#E`-!s+5S=T!s;2!#Ex6!%B3-!%B#GpB113E!&`G,Q3sO2Q;<Q8^!%Aj%8U!$c&-3NQ25fOQ1eO2fO!#G%/!%$-$Pf>fUf|p!,qn%3>p+03Bp+03FODS=!#F`$!#G>$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB2130i3F!%@m%!%>q$Fi3G!s7&!%?6$!%B~$L!s2$!%>A$!%>S$!%>e$!%?0$!%A2$!%?N$!sm%8!sJ-!tn$3:!s+$;!s+$<!s+$=!s+$>!sz-!%?x%!s2$@!s+$A!s+$B!s+$!%?a%!s+$DQ<xe!#cA%!#KL%Q8hQ<gQ7WO2S=V!y]+!y|$=V!y1,O2eg03bCS=WQ<gQ<iO2eQ2hp-0Q6_!#Wp%<jO3g03cNS=X!#X9/X!sG-S=YO4Q!sl%=YO2!&#9,101eQ<keQ;bQ<mQ<w!$pJ1!$da&9b!#X5$=Z!$oh'!$Ky$=Z!$Ky~!$KyiUO3S=!#M^$!#mM~!#mM~!#mMP=@Q=BQ=CQ!#I^<!vi69:Q=A!$la4!#x%[!$KoK!s+%;Q;1!$lU$!#;B'S=\!$%pO<H!#6`%1!%60$!zr%]!#6<3!$Km0XO3S=!wy%9!wg-Q!x9-!$lP~!$lPS!$lJ2!#3a4TO2S=_!#S`%!#3a&_!v2/`O2e!~q&7o!#3_6lO3Q!#3Z:lO3S=a!#3Z+a!#3Z5m!#3Z$oQ<v!#dl,g!t]%9a!tU&b!#ddT!{S%!{k5!#3DVf:Q6?O1!#3H+!#daG!#cO[<}!$21+!#av-!#^zl8CQ!#^R'!#]n_ff@!#]nE!{;%!#]n~!#]nAeQ9iQ9kQ9lQ9nQ9pQ9rQ9sQ9uQ!&5[2!#[?~!#[?U!#7HE!#HHJ!#XA,!#VhD!#V-~!#P^'!#V-8!#L+~!#L++p!#K|O!#Kk,f4Q!#KR,!#HG~Q!#G6f!s+$F!s+$!#Fx~!#Fx^=b!#Fx9kO2S=c!#Fx1c!#Fx/!#::&m!#::6n!#::=nO3S=d!#::+d!#::5o!#::$qQ<u!#::+5!tZ&4q!tR$!$;g~!$;g~!$;g3!$`TQ!%S''!#BVO!$`C'`Q<!%QY&!#BT8!$`A+Y!$70~!$70~!$70W!#Ha~!#HaM!$_bJG!#\r1!x{O!/Ek&<!%Wo$!#n<2!x{,!$_L,\!x{0!#HO~!#HOf!#5&5rO2S=e!{a&!#5&&e!uw,!#5&,s!#5&6p!#5&=pO3S=f!#5&+f!#5&5q!#5&$t!$C&%21Q6;Q=Z!#\{'!$-l$2S=gQ!+Hy%3dXS=h!t@+1p!'fB%UO3S=i!#5Xy!{mp!{jY!%P2g!';/+=jQ=\!%OcH!%OM$=1Q=]O!%O39XO!%>i~!%>ioQ;bQ=gQ=i!#[H~!#[HW!y&3!#w5%!y/+!#W4@`Q89Q;1!#t+'!xD9Q=g!'V~~!'V~^g03e!#3P+!':8$!$UE~!$UE~!$UE3!'d3+=j!#:5O8BQ=1!#9}4Q!#aO~!#aO~!#aO~!#aO~!#aOTaQ6RO3S=k!#?z]!#aO%Q=!&\x$!#?z9Q!#a=~!#a=pQ5Fg03fmS=l!'so'!+q\$!+s=+1MO2S=m!+<C+=lQ3WQ22g03g!+<z+!+<E-!'8`'!#7{~!#7{~!#7{86hQ89Q6R!#7{Cm!'g{~!'g{_=nO4Q!+^5'1oQ!+]x,1`Q1oQ8rO2S=oO2!%LO$8f1g03gi!sX-`Q1<f1O2S=pO2S=qQ25Q=pQ=oO2S=r!#DZ$!s<+!s{%!&eh$O2S=sQ8{Q=qQ=r!sJ4!'?\,MO1S=tO2S=uO2Q8}Q=qO1!%]{@=pQ=p!%]o%=pO2Q=oQ=u!'B=81`Q!'C}D`!sS&!'B=41`!'B=:oQ1o!'Ci&oO2Q8rQ=tQ93OBO<O6f0O4Q=s!{{~!{{Y!vs&!|%2!'&wx8aQ!&&gL9\Q6QQ=kO!$6U4!tIW;!tIT!&7y,!#bSH!vj'!$'A$c!&'T$5f1Q1`Q8c!#6J%v!$'e+!'+'$Q25f2Q;K!#X?7cf0!}&&KO2p,1SfI!#XB~!#XB^i3H3Hx!#`f$H!|&&!+j1%O8!$dk2!#sU%!$Mt$wO2Q=`!#3B%!#Pk%Q!#Pf-PQ=wO1g03hPQ1wQ7n!'@|%!#Pz%!#Ry%!#RY/<rO4!#S%4s!#S%=sO3S=x!#S%+x!#S%5te!$g7/g03i0!st/!$bi$!sw$O2S=yQ<jQ2jQ=yQ<l!s/'n!s/'p!s/'sQ2kQ=y!$Dz-S=zO4S={eQ={Q6~Q6ZQ6ZQ;zQ1CO2S=|Q5KO2S=}Q=}Q6ZQ!s7$p-0f0!sM+p-0f1g03j?S=~!+@i%6\Q1=Q5K!%uv+72p+055!$`Wa5!s1&!$lE%2!$`WEf1O2!'U8$f!'S>$3I1si3J1kn200112i00012113I13Ji3K1a!s?%3K!s?&2i12kpB013KS>0Q6\!u|%Q6\!uw%!$aM$O4!&>y+S>!tv$=}!sS7TQ1nO4Q4[O4S>2!sN&!sW+!s8+!s`6k!t543!sS=rQ51!t5+4!t]?23!sN+5!y7$}O1S>6O3S>7O3S>8O3S>9O3S>:O3S>;O3S><g03kJS>=!x_&1gQ1`Q1wQ1aQ1wQ3DQ!+o2+>>!$Qp$>?!'-i$!s@-@Q1u!#Cb'3W!uQ+1S>Ag03l[S>B!#;0%>AO2S>C!#Cr~!#Cr~!#Cr?!+rKC!#GO-!v\'!#D+~!#D+_>D!#{3M=5Q=7Q=8Q=9Q=:Q=;Q=<Q==Q=>Q!$Wv2dQ!y`+E!$Zw+>>Q!$Zw'>?!$Zw$!sN+F!$Zw,>GQ9j!sA,H!$Zw/>F!#Ew$>F!$Zw0>IQ9m!s[,J!$Zw/!s[%2Q>F!$Zw0>KQ9q!s[,L!$ZO+>?!$Zw->MQ9t!sN,N!sN-FQ>>!sN,OQ>?!s=&!#~^~!#~^-fMQ:FO1S>P!vC+f!+1p$fH!vA&S>QfU!sL$!sI,P!sI%P!sI&!$#LM!$#@?Q!#H+5!s%'!$Z<%!'+#4Z!''w+_!s/'S!sF-UO3S>R!#9%%!$Z|+!''K'L!s[-!t%1=E!'+z134O2S>S!''A,!''C'Q!$\+2O!$\53[!u14SO3!$\5'!sp&!$[M-!$[>C!s+&5Q1Cf9O2f9!$[?,!s21!$Zx09Q:dO!''F<9!$[d$!s\5!t8%8O2!#@=$f1!se:!s614Q!'+\%!$pM/!$3wY!'&eJ!'$y%5O2S>T!&~12!'&k'1:!'2N$k!'&]d!$VCB!t?&xO2S>UQ6QQ!'%pe!$/#I!&QL%!s2$>TQ8FO3Q6hO3!'%@6!tt%1!#=Q'VO3Q>U!',t~!',t111Q3O!tJ%W!#MsG>W!vl~!vl7!vf+`!va89\O3S>XQ>W!vT~!vT,:i!vD':y!ur~!ur%!|Y0oQ:i!uYN!t#@:k!',?9!v6V;!&~4$!s2$9\!&z'$>Y!ybH!xJ&Y!|,&!&Yn'3!#fw&!|X$>VQ8;!|R&O!&{+<!$8f]p!s+$qi3L4__x!$]N$Li3M4__x9!s4$!#Rh$!$Aj9!s%5!&yv'!&y,'Mf9!&yv3f:!'F2%!#=l$!$^'+wQ=R!#Ei+!#Bh'f5!&vm$O!&za39!#>_$9!sq5`f8!$^v16O2f;!sk7:O2f?!sc-f:!s[,7O2f<!s[-!sG%;!&zb$!#b=%!t9$[O2S>ZQ;;!$%:';;!uA1>Z!#LC$f:f8!#K~-O!&]'6!s+G!$<GB!&xu,3L!s+$!,B^$!$F>+25f]!vY$!v$&OO2fBfOfVf]fAp,1SfPfWf^fGf>fUf=f\f<fcp+01VO!+{|$!#JM$!$<M;i3N!$\X%!$;n$Ni3O!s7%!sN&Oi3P!s7&!$;B$Pi3Q!s7&!$;}$Qi3R!s7&!$<`$!#JT$!$=J5i3S3H1!$=E$Si3T3H!$<\%Ti3U2r!sd%Ui3V2q!s2%Vi3W3H!&xv$3Wi3X3H!&y<$3Xi3Y3H!&yZ$3Y!sk'Z3H!&z7$3Zi3[2r!sR%[i3\2q!s2%\i3]3H!&zm$3]i3^3H!&{3$3^i3_3H1!$?,$_!tr'`3H1!$?L$`!s+$!$?X~!$?X?O:Q!#YdC0!%;=bl!#Yd-4m!%;=F>[!+;%8O2S>\eQ!s&&S>]Q6~Q=}Q>0Q>2Q>;Q!#VI&!tv$3C!#~J%8rg03n=S>^!#U]%8rO2S>_Q=n!#iW~!#iWZ!#yV>!$p=9!+DjA!#y@$!&xCR8dQ22Q=v!&x;~!&x;t!{7>>[!$[0$>`!+#f-O2S>aeQ!s&&S>b!yk-1Q>:Q!y}39Q!sJ03Q>8Q!#]Z->@Q1g!#]#'>AQ>BQ>CQ!#WxO>EQ>GQ>HQ>IQ>JQ>KQ>LQ>MQ>NQ!#Tw~!#Tw:Q>PQ>Q!#T7z!#R;2!#S1&=E!s/&>!s8'>R!#R0<!#R-=!%,J2!s6'3Q:b!#Q`%!#R,+!%-#:!s<3:a!%-b2!#Q,E!}v9=I!#F>Ai!#O9~!#O9@!#MN%RO2S>c!#OD6>X!#HxP!#O%e55!#O%$d!#HE&=L!#Kc~!#Kc$c!#Kc/>d!ui8!#Jo[!%Cc'!#JaF;3!#Ja@9\!#Ja?!$\Ae!}~91f5Q25f4!#IY6;8!#G>0;7f6!#He65O2f8!#He-6!#He+4O2f7!s[4!%%c$[O2S>eQ>e!#HX'>e!#HX1e!#HX%5f4!#HXO!$]aI!#H$$U!#H$-NO2fNfUp,1SfOfVf=fTf<f[O!,DG$!#<,$!$]ZvS!s+$[!s+$\!s+$]!s+$^!s+$_!sJ-!#EX~!#EXc>[!'5l8O2S>feQ!s&'!#<z+4Q>7!#<z+3sQ3p!'$P%8rg03o^Q!#C|~!#C|~!#C|5!#3\@DQ!$]4-!#3\GHQ6R!&fv%E!#DYP22Q;I!|l&0Q1{!&t2%S>g!}D,g!$?/$;J!#D{02sp!#D|~!#D|~!&vk3O2S>heQ!s&'!zV,5Q>6!%+X0!t#7!,>~'!%+b'!#L>1p!&uQ%8rQ>!{1~!{1~!{1:!'ELC!s+%;!z_+!#L:R;!'U'%!'|G%!#LA~!#LAt!%$M0!zQ;>`!&mf-O2S>ieQ!s&';]!zI%!&m12g041?S>j!sy&>[!$+y+><O3S>kO3S>leQ>lQ5MQ6F!$'_%mQ>kO2Q1IQ>mg042KS>nQ29g043XQ<b!xq$ZQ;zQ;z!#7a$jQ;z!,@'%!$&{$Q2kQ;z!&c,$!#VO$!&_l4!+zd$!s2$2MO1S>o!&][4!sd7!2XN0>oO1S>p!s_D!2U#0!sWL!s+-!2Z_6!#XL&O!s/'[!sn7!tJ-!2W_4!tG@!u252Q4v!tV5!suG1!su4!s2$!su%S>q!sxL!vl4!s%%!sh;!xp=!si/!s~5j!su9!t#42R!#\b6!#\n/2kg044aO1O5S>rQ7QQ6!2Y]$!+T0$!s/>kQ2h!t#,S>s!tC$?!{C$Q6z!{^$!+pD'>t!sD6a!#}w$!s<'!sJ8u!sJ1!s<&w!#R_$!s<&!$<A/>ug045lS>vQ2OQ;|Q<cQ3XQ!#`X^m!s@'4p+04n!#`X8O2Q=zO5O7Q!#3B$wdQ>wg047>p,2fxQ29Q!v~%>sQ>u!tg&=zp+052!ti]n!ti0o!ti9S>xQ74!#bD$Q!0l~&50Q2Qg048O!wm$RO1S>yQ!#4^'30!#4l+UQ2[!s4,r!sK,4V!s=,<Q4W!s40X!s40Y!s40Z!s4,T!s/'V!s/'w!tF-3!sO,e!sf,7@!st/7A!s40B!s40C!s40D!s4+;w!s=-F!s=,x!s='u!sF-I!sk0J!sT,v!s=-L!sK0M!s40N!s40O!s40P!s40Q!s40RO!#8~,!s$aS>zQ2jg049^S>{g04:j!,SD,f!&sG$>{O1O3S>|Q2~Q7`!tZ%<[Q!&&9'!&&$'!&%o'!&%^'!&%M'<aQ!&%V13!+a|$2Q<!$?F%}!&tu$!sJ/!#an'!sB634!s=84V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=86i!s=87=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=%!&1f0!s$c!t4$hQ<i!s/&7o!s/'m!s/'s!sJ'rQ2kQ<!'-N$>~!sh/!$Q[$<hO2S?0Q!&,l$!sa%7o!u@%!s=0m!s=&kQ?!'3N%Q>~!sn&=}Q;zO2S?1Q6\!s4%Q>5Q7!'$c%!s=04Q7u!s=63!,]6+!sB42Q7a!s=6!,]i,!te$!#>$/O9S?2Q;`!#I9%5MQ6Zg04<6S?3Q6F!'5c$2S?4Q6\Q!s9,Q!s[$O4S?5!#I?$?4g04=E!#=7+6U!#=:%!#?%4>x!#=}%S?6Q!'6o&8Q?5O3dQ6Vg04>LS?7Q16f0O1Q16!-CY$!',e$6f2O1f1f0!':O'6`f3!-L2$`f3!,m>$S?8!$&Z-Q6!0xZ%!s/%0O2!sc&6f3O1!sA$!$F#&?9Q?!+i}$6f4O1!t$$!sB&g04>j!-Ed%3f0n20!$XA&12!s-%0i3a2b2pB013ai3b2b1!s2$!+qJ$kS?:Q!uM4?9pB113a!s+$bpB1!sO$;f0Q1<Q2PQ1PQ2OO1S?<!'D{&O!w8%!uM$!sK%!uO$Q1<Q?<O2O3d!+c&$3Df6f5f4f3f2Q8nQ>mQ>k!s+$!#No&!#}:$3!#}:boQ!#Au,50O!#}:E?=f0O3i3c1l!v@$cf1Q>n!yT6?6O7f0O6ON!,t3-g04?NS?>Q?=g04@YQ?2O1S??!-iO$1Q2!$^X&!2{M$4Acg04C1Q;|g04D?O2Q??!$FX$mO3S?@!vn$!,su+5!1Dw5!tD%EHS?A!$]\$51Q?=Q?2O4!,ui95!1Fk%5!1Fk3!'5d$!u2$FR!u2&BO2O1g04GZS?CQ?=!s_$g04Hg!sG&DO!,v3&!#hA&!,uN$!,wC/?>!xC&4!$]=b0!xC01!xCHEQ!wI0!vv56!vv8Q!vq+2Q?E!vq@!0HC%52!vq:EQ!vg%Q?CQ?E!sy&!vX9!,zsE55!t=&3!,zs4g04J0S?F!sE%1pQ!,wL$!+tQ&52!&N-$!#m8$!,{5Q57!,{5G!xa26!xac2!xa03!xaHG!xaC8!xaB4Q?G!xa@!-zu%54!xa:G!xa/G!sy&!xa3!vG07!vGc3!vG04!vGHHQ??f1!vG51J!#:S$!vM&9!vMB5Q?H!vM@!1Qb%5!1Qb11!vM'H!vM/H!sy&!vM1!|$G9!t5&7!-'u5!{{%7!{{66!{{%5!{{X;!{{H!xT+9!xTc5!xT06!xTFQ??f3!xQ86!xQ-<!xQB8!u7&:!u7c6!u707!zeHI!ys@!/%|%5!/%|14!ys'I!ys/I!sP%!ys4!v;47!v;-=!v;B9!v;&;!v;c7!v;08!v;HJ!v;@!1Yf%5!1Yf15!v;'J!v;/!~K%!v;1!}-G!0Jy%5;!}-<;!}-6:!}-%9!}-X?f1O2S?K!}1D!xE29!xE$!s^3!x<0<!x<&>!x<c:!x<0;!x<HL!x<@>!w/&<!w/18!x<'L!x</L!sP%!x<2!u_-=!u_&?!u_c;!u_0<!u_HM!u_@?!u_&=!u_19!u_'M!u_/M!sP%!u_-!zsGA!t1&?!zs<?!zs6>!zs%=!zsXC!#8{H!wf'?!wf&A!wfc=!wf0>!#9'G!wc>!0G&%5!0G&1<Q!']3,5B!u'c>!u'0?!ykHN!y,/N!tr%!y,0!uG9!1^h%5!1^h$S?O!uJ+=Q1P!#j`$?P!y+&A!y+6@!y+%?!y+0S?Q!%:D+!tG-!t,3!vQ+C!vQc?!vQ0@!vQHRQ>y!vQ+R!uW%>|!vQDD!vQ&B!xr1>Q!vF+B!vF6A!vF%@!vF0!{u%ef0O1Q?QQ?:Q!#Vh'SQ?P!#V`&R!#V`2S!#V`+P!#V`/!#8<&K!sM$R!3_R&<!sj$dO3Q?PO3Q8nQ1=Q?P!}X$!u[9!0D;%5!0D;$S?S!u^+@f0!u]&D!u]6!&u,%B!u]%S?T!u`+012lf1Q2Sf0O6!tE;E!tE&C!vz1?!#4H+C!tC6B!tC%A!vz0g04K8!#5aC!1eJ%5E!#5a;E!t?6D!t?%C!#5aW!1e_Cf@Q;b!|F1!wE-!th$T!tB-!#=w'@Q2UO2S?UQ2WO3S?V!sD3YO2S?WQ2\O3S?X!sD3^O2S?YQ2eO3S?Z!u201JfB!#DC,!0IB5S?[O2S?\O2S?]O2f0Q;bQ?VQ?]g04KRS?^!z1$U!~T0F!~TcB!~T0C!~TH_g04L0S?`Q>z!vO$!$-Q$Wf<Q2U!'~a%=Q2WO2S?aO6Q?V!|>&2W!v%$IQ1=f0!w%$!{;%Q?aQ1JfA!ss$f0O6i3d1!$@r$d!u|$XQ?\Q!uw&W!#=]&_Q!tP&Y!tP&1PQ2[O1S?bf<Q2Y!tX+?bO2!,?I%!sf$?b!}x,b!t`0\!t`,!#3O+?bQ2\!#3O&[!#3O1?b!#3O'2\!#3O1!uH$Y!uH%!uC-ZQ?[!uC'Y!uC4^!vm'ef<Q2^!vm,eO2S?cO6Q?Z!vm'e!u30e!u3,c!tK&^!tK0!zN$f:f1g04M:f1Q2lQ2lQ6Vf0O5O2i3e2HrpB013!&$l$0!%@:+i3f3Hms!so$f!uV%i3g4__rc!s4$g!s]$fi3h4Hinv!s4$h!%LY$n211100001012!#h,%!sF$Di3i3Hf!t@%i!sSEj2HR!s2$j!sRC!~c&!sL&0!sL-122000i3k1e!u-$ki3l5Hacc!uQ%li3m4Hac!uK%mi3n4Hsok!s4$ni3o3Hfb!s3$oi3p3Hv!s3%pi3q5Hpin!sk%qi3r4Hsc!$Ha$ri3s4Hsc!$I5$s!-\#F!215%4!215;4ip+04hp+04!215S4!215Eei3t2C!u$%t!s+%i3u4C15!$KW$ui3v3_H4!w4$vi3w3AS6!s3$w!w;+0!x5;x3_H!zg$3x!sSEy3_H!#n<$y!sSEz3_H!#n]$z!xj7!sS1{3_H!s3%{!sSE|3AS!t$%|!sSE}2_H!s2$}!sR?!|Q%~3A!$o4%~i403A0!s3$40i413A0!yX$41i423MZm!s3$2i431T!s1$3i444Wlb!z4$44i453Ww!s3%5i463UW!sf%6i473UPB!s3$7i483UT8!s3$8i493UT!sM%9i4:3US!s@%:i4;3US!s@%;i4<1U!s1$<!z~G!#U$%4!0x{;4;p+04:p+04!0x{S4!0x{Eei4=3L8!wX$4=i4>2L8!s2$>!x+D4?4L10!{@$4?!#4BC4@3L9!{`$4@!sSEA3L6!t$%A!sSEB3L1!t$%B!u'EC4L!$Hp%4C!t%ED3L8!sS%D!sSEE4L12!vh%E!sTEF3L7!wM$4F!sSEG3L4!t$%G!sSEH3L2!v[%H!sSEI3L3!tU%I!sSEJ3L5!w0%J!sSEK3L4!vZ%K!sSEL4L11!tV%L!~jD4M2G!sR%Mi4N2G1!s2$N!s^+0!s^8K!t:$yi4O3SST!sY$O!yFEP3SPB!sS$P!sSC!s+$z!sLH{!sLH}!tmEQ3SSS!tm$Q!sSER3RTC!sS$R!w&C!#4kE2!05f%2!05f;2\p+02[p+02!05fS2!05fEe!x@'S2A!zU%S!xr?!u{%T2A5!sR$T!sRC!x>20!x>~!x>+U2A!{4%U!sREV2A!s2$4V!x<g!#`6%2?!x<<?p+02>p+02=!x<TC!#:%GW3HHIpB214Wi4X3Hfl!s3$Xi4Y3HKF!s3$Yi4Z3HIN!up$Zi4[4HOU!~,%[!xlE\5Hstrm!sU$\!w%E]3H!~\&]!sSE^3HH!xW$4^!sSE_3HPV!sS$_!sSE`2HW!sR$`!sREa2H!~o%a!sREb3Hsp!sS$b!yYCi4c2H!#3C$ci4d4HGR!vd%di4e2MF!s2$e!tAEf3_H!}b%f!sSEg3_H!}c%g!|oHv!sLC!y7C!s+$x!sLH!#H4D4h2Zs!u4$h!sxH!#91~!#91/2!u`+i4i2MP!tr$i!wUEj2M!yq%j!tRHy!sLH!#;w~!#;w5k3Hsc!u;$k!sS'1!{Y<l4El!-M|$4li4m3Eh!s3%m!xjEn3Ew!sS%n!sS=i4o3HS3!sM$oi4p3HRZ!s3$p!t/Eq2H!#4H$q!u>+0!u>;r4Hlen!sT$ri4s3H!uK&si4t3P2!#9h$ti4u2Q!#B6$ui4v3Q!#FK%vi4w2Q9!s2$wi4x3Q1!#C^$xi4y3Q!#EB%yi4z2Q!s?%zi4{4HSPL!s4${i4|3HA!#3%$|i4}3HDI!s3$}i4~3!th'~i501YpB015!tF$2ji512m!tk$51i524reg!u-$52o").
Qed.

(** * +0xf00 (both, flush_pending's return): last ? (a0 = finish_started (2), bi_used := 8 (`+0xf20 sw`)) :
    a0 = need_more (0) (`+0xf60`); on to the epilogue +0xf24 *)
Definition f5e_mem (m : word -> option byte) (lst : Z) : word -> option byte :=
  if lst =? 0 then m else wbytes m (zw (S + 5944)) (Z_to_le_bytes 4 8).

Lemma f5eA : forall regs m1 m X lst,
  DI m1 m X -> AF m -> SPLA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lst -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5928)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> 0 <= lst <= 1 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf00)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf24)) : word) (f5e_mem m lst) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * lst) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 18]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.    
  intros regs m1 m X lst HDI HAF HSPL P19 P21 P24 P2 Hlst. open_m2 HDI HAF HSPL. unfold f5e_mem.
  assert (E : lst = 0 \/ lst = 1) by lia.
  destruct E as [E|E]; subst lst; cbv beta iota; cbn [Z.eqb Pos.eqb].
  - run_genv_open [(19, ELit 0); (21, EAdd (EVar 32%nat) (ELit 5928)); (24, ELit 2147450880); (2, EVar 33%nat)] 6%nat [true]
      (@nil (option expr)) (@nil (nat * Z)) (@nil Z).
    6: (fp_hide; obF_acc_cut).
    5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    1: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    all: try solve [spill_rd].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F5E0" g; fail end.
    clear_aparts.
    first [ solve [ exists R; split; [exact Hms|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F5E0" g end; fail ].
  - run_genv_open [(19, ELit 1); (21, EAdd (EVar 32%nat) (ELit 5928)); (24, ELit 2147450880); (2, EVar 33%nat)] 12%nat
      [false; false] [RVal (ELit 0)] (@nil (nat * Z)) (@nil Z).
    6: (fp_hide; obF_acc_cut).
    6-7: (try symexF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
    5-7: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    1-3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    all: try solve [spill_rd].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F5E1" g; fail end.
    clear_aparts.
    first [ solve [ exists R; split; [exact Hms|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-F5E1-MS" g end;
            match goal with |- ?g => idtac "FIN-F5E1" g end; fail ].
Qed.

(** * the epilogue (both): +0xf24 restores ra and s0 - s11 from the frame (SP + 232 .. 136) and returns *)
(* the stops with the restored ra (EVar 36) as an even return address too *)
Definition dsCAe : cfg := CFG [] [] [EVar 1%nat; EVar 36%nat] (c_stops dsCAv) [].

Local Ltac run_gene pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAe in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_gene_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAe in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Lemma epiA : forall regs (regs0 : bvmap 5 word) m (r : word),
  FRMSA m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1 = r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok r ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf24)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R r m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = r
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 26 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 27
    /\ (forall r' : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r' [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r').
Proof using HF HH.    
  intros regs regs0 m r (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27) P2 P1 Hret.
  rewrite P1 in C1.
  unfold cell in C1, C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27.
  pose proof (u64_range r) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp0 & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DSTORED_FRAME6a in HHI.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  run_gene_open [(2, EVar 33%nat)] 30%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
     RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46); RVal (EVar 47); RVal (EVar 48)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64);
     (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64);
     (48%nat, 2 ^ 64)]
    [bv_unsigned r; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22);
     bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
     bv_unsigned (getr regs0 27)].
  6: (fp_hide; obF_acc_cut).
  6-18: (try symexF_acc; try fp_unhide; scm).
  5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
  5: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
  4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
  3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
  2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
  1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
  1-14: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-EPI" g; fail end.
  first [ solve [ exists R; split; [exact Hms|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-EPI-MS" g end;
          match goal with |- ?g => idtac "FIN-EPI" g end; fail ].
Qed.

(** * The stored block's tail (both): +0xec4 -> +0xf00: block_start += len, then flush_pending is CALLED
    (FlushPendF6a.call_fpA) and returns to +0xf00; last stays in s3 (callee-saved). The last test and the return
    value are f5eA's, from +0xf00 *)
Theorem f5A : forall regs (regs0 : bvmap 5 word) m1 m Y len,
  DI m1 m Y -> AF m -> SPLA m -> FRMSA m regs0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 152) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 152) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start Y -> 0 <= len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start Y + len < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.fp_preA ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_block_start Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start Y + len)) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xec4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf00)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_block_start Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start Y + len))) /\ AF M /\ SPLA M /\ FRMSA M regs0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5928) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6A.K34A.K34A regs R.
Proof using AMEMCPY HF HL HWF TFBITS.    
  intros regs regs0 m1 m Y len HDI HAF HSPL HFRM Q8 Q24 Q18 Q9 Q20 Q2 P21 Hbs0 Hlen0 Hbs1 Hfp.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  (* block_start += len, to the flush_pending call *)
  destruct (f5aA regs m1 m Y len HDI HAF HSPL Q8 Q24 Q18 Q9 Q20 Q2 P21 ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & A10 & A1 & A21 & Hfr1).
  assert (HDI1 : DI m1 (f5a_mem m Y len) (set_block_start Y (ds_block_start Y + len))).
  { unfold f5a_mem. apply (DeflKit6a.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | reflexivity]. }
  assert (T1 : DStA6a_4.TOPA sp m (f5a_mem m Y len))
    by (unfold f5a_mem; s_post; exact (DStA6a_4.TOPA_refl sp m)).
  assert (HAF1 : AF (f5a_mem m Y len)) by (unfold f5a_mem; s_post; exact HAF).
  pose proof (SPLA_top _ _ HSPL T1) as HSPL1. pose proof (FRMSA_top _ _ regs0 HFRM T1) as HFRM1.
  (* flush_pending(strm), ret +0xf00 (FlushPendF6a's contract: the 112-byte frame and __asan_memcpy's window fit
     below SP: 240 + 112 + 4096 <= 4480) *)
  destruct (FlushPendF6a.call_fpA ROM mem S p zp ds flush ra sp K FR RNG HA
              ltac:(unfold DSTORED_FRAME6a, DSTORED_FR6a; lia) TFBITS AMEMCPY HF (zrh_O _ _ _ _ _ _ _ HL)
              R1 m1 (f5a_mem m Y len) _ ((waddr! (AddrAU.f_deflate_stored + 0xf00)) : word)
              HDI1 HAF1 A10 ltac:(rewrite (Hfr1 2%bv eq_refl); exact Q2) A1 ltac:(apply ret_ok_even; reflexivity) Hfp)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & C2 & C1 & Hfr2).
  (* the walk's frame across the call: both memories agree with the DI base outside the lz write-set *)
  pose proof (DI_topV m1 _ M2 _ _ HDI1 HDI2) as Hag2.
  exists R2, M2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HDI2|]. split; [exact HAF2|].
  split; [exact (SPLA_top _ M2 HSPL1 Hag2)|]. split; [exact (FRMSA_top _ M2 regs0 HFRM1 Hag2)|].
  split; [rewrite (Hfr2 21%bv eq_refl); exact A21|]. split; [exact C2|].
  split; [rewrite (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl); reflexivity|].
  split; [rewrite (Hfr2 24%bv eq_refl), (Hfr1 24%bv eq_refl); reflexivity | k34A_chain].
Qed.

End Walk.
End FXG.
