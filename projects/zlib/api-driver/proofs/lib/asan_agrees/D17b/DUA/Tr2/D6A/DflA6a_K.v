(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 83bec5a427062ff98848b19723b16ff6 *)
(*                    (ASan deflate() G5, footprint form): the trailer, part 3: flush_pending's return (+0x2b58): wrap > 0 -> wrap := -wrap, then a0 = (pending = 0), to the epilogue (tr_retA). Kit: DflA6a_1's (               ). *)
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
Ltac2 kr_t_DflA6a_K () := KReplay.lz_vm "#%6CC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF!szi!ty+5FRMSD!syp4SPLD!y925Logic2eq00C8!y1UPropExec4getrK!z_D!{t>1Z!{m/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!sC=pow!wY9or!~-/!vM60C!~&r7ds_wrap!t^83and00!u><2le!xJ@1!t{s:ds_pending!tc>t!y&Y7BitsLib2BR!}8g6Segs6a8s6a_segs!#5{qF!z:>mul!w@s>ds_lit_bufsize!uCrRZ!t~s9ds_window!|?wprev!s~whead!s~wstrm!w$x_!x{$!t$r<ds_hash!t'$!#:Y9x00I!~DU4LibA5ExecF7mstepsF!#;Iamkst!#34m7s6a_rom!#>Ao7pc_epiA!wnf>Ref!wq&Trl17td_post!#EY;4bool00C!sF<neg!#<P=eqb!u'f6ZIface4Z_OK!sum<Z_STREAM_END!#9h`6BR_ou!#:UY8DSLayout;dsl_scalars!sqb:dsl_arrays!vOf9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#AZ&_bufC!#C^7notK!#PEB2!v2`5cell!xUc8p!#=[%!t{<3nat!#Jb3!sE21!~Sm7arr_len!sxrge!~[c6p!#?{$!sldhea!{/[Z!#47&z!#47k6p!#@J$!t_a9zsl_inpu!#=Ag<DeflBlkApi6a:zsl_outA!#U`h!#G:+6RZmisc!s{q3CST!sxq<region_facts!wmb6zp_out!#>M;6of_nat!#?3;6length!#Q'scs_out_!#Iju<cs_avail!#>=]!v\'5zp_in!tps8cs!|Hm!yM,5dsh_K!szq9dsh_flush!#`vq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twwfr!s|r!~A&s_amem!u{k8amem_rng!{\V3D6S3DS68ds6!#Ag^!|H'8z!#BW%I!#bi<0!#?I;4list01I4!#4d%9micromega:ZM!s1';!#4y$!tj$!#kx=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{L-CZ!sT$Checker_sound!#lM72eq!#m,-!#V371!t:A=!t:0!sR6!{z&4find!|_@3!sD@!vVF5!#ZLgRtCellsA9rt_c!s0$!#6jcShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!#;S14rwin!szg4DS6a@ds6a!#T\/!#Sy^4cell!tjl<!tj/!s|l9!s|$wrap!#O:fadler!#Fqv!t#%!tpa<zsl_total!#Hfu;cs!t&,!#Gmo8apart_ij!#6R5;ZifyClasses;rew_iff_rev!#\S2Peano2lt!siB5mkrelI!#Z[?!#yt34Znat5Nat2Z6inj_lt!#;gH5!x=Y:FillWinMem5!v8$!ub,5Lists7ListDef3nth!#AE<prod00!#FkY@!#Vp,_free:zr_!#Hd%K!tAA!#^:m3arr!$&o@;bv_unsigned!#bV78eq_ind_r!#la<lt!#l~<6ltb!x^$!#Ge?!#B26!#HY:2!yRD5Psatz!#E\7!sO84!#>n=3Pol!$/5A3!t6K!u\O!#@RE4!|SI!$'Xs8set!#8]$!y$<op!sC=8eqb_spec!}0<7reflect!#t33!zP%6!zP%!#xR^3rdn!#jkC1!$?$:?!s<26BvBase=Z_to_le_byte!~C-!#3z06Forall02I!#>vX!$4t$8sidecon!#4OX!sn/c_deno!#]`Y9!sl%Tac3mkE!#`t;3app!t/c6NoVa!#n\Z!sm,2F0!uadF0'K!x'i5!snY!$:i,4expr0:!snj3!snj2!snj1!w-j!#QoB2K!$JK?5Instr;branch_!sx$!sXU4!uBj3!sn`6!#?j$01!u6T1!#F2g!#QI$Sym6sh0_r!#tfY!$CR-ed!#7NRbytes_le_to_Z!~lc=symex_read_le!#A><modulo!sF<9mod_smal!#H&<:comparison!#cb=!sL/2!t=<7div_mo!$?7<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!u14!uW%e!#BTJ5!sOK7!sO6!#bL27!#h>75Fals!$Rsj!|0+<sh_!#O?$sub!#?5B1!#>E_9scs!#>Fh=!t^%_of_rev!#b$73and!t~[!t7,7pins_okI!#9`h0!#47dvv!uJc8vb_go!#@te8f!soj7rg!so$I!#9jf!#Un>9is_nonneg!#W#59SatDivModCZ_div!sP&!sW'!#30:>pow_pos!sNC:pow!sJ'!u^_7flat_ok!#G-<snd!t0`6sok!t/@fst!#;TJ>Riscv!sE+8store_ok!yIc>!#;W$!su'!#6/2!#\V%e!#[lEe!#\zA7!#]e%!sMB9and_morph!#X/8!#^O$fl!smB6mkapp2!sLB3in!#_l68ZifyInst7Inj_Z_Z!#_MDa!#SJ=6to_na!#7Sc8!~<&!#3,V!$Mn,6acc_in!ska<rng_acc_litZC>!#<7d8DflA6a_K3FXG4Walk4FRsd!t%y3FRs!t$|!#myY7!xV%F7accs!~7\!sl'8run_accs!#KE_3cfg01!#9D_5aview0!#Tuc;entry!$o6$!v9a<symexF!#|'%!uR_9sym!$pp%!vCa6s!uT$00K!slg!tZa!uK-!#]C`3run!$jH=N00!#ib@5bv_eq!#=y`reg!|Z]!vu+_reg!#Bzc6reg!#6uX!#Ci0chang!$R%Z!sn-sr_pi!$U=Z!~;'sr_i!#AZainv!whc4s_pc!sh`9mem!#Mh^!v-+_log!#iaU7CatExec6wbyte!w[W!#tt'Slow6_1_freeD!#iZ/_mod_eq!#;?x;DI_s!#n#$D!$+@q9AF_!v6&!vx]D!$KA$_!v00!x[Z!$+;$;sub_frange!$sAq3GDo!ti`A!ti-_lat!$&HZ!su&@!su/here!$9%9x!#W~[!t6&cell_write_other!#{%;tra!#4ia6sr_get!#ipi=C3!#:i$7tactics<f_equal_hel!#v[=lt!#v[A8BoolSpec!%#>g!$m31?!$5-&!$m;%".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_H.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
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



Local Abbreviation TREG := (DflA6a_H.TREG S p flush sp).
Local Abbreviation TCALL := (DflA6a_H.TCALL S p sp).

Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-TR" g; fail end.

Local Ltac tr_run pins dirs rds vbx pvx :=
  run_cfg DflA6a_H.dfCA8
    ([(2, EVar 33%nat); (18, ELit 2147450880); (27, EVar 32%nat); (13, EVar 35%nat); (11, EVar 34%nat)] ++ pins)
    200%nat dirs rds vbx pvx.

(* after the call: sp, s5, s0 = wrap's shadow byte, s2 = &wrap *)
Local Ltac tr_run2 dirs rds vbx pvx :=
  run_cfg DflA6a_H.dfCA8
    [(2, EVar 33%nat); (18, ELit 2147450880); (8, EAdd (EShr (EAdd (EVar 32%nat) (ELit 48)) 3) (ELit 2147450880));
     (19, EAdd (EVar 32%nat) (ELit 48))]
    40%nat dirs rds vbx pvx.

Local Ltac open_t HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & _ & _);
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
  let C16 := fresh "C16" in let C40 := fresh "C40" in let C48 := fresh "C48" in
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (ds6a_wrap _ _ _ _ Hsc) as C48;
  let Z96 := fresh "Z96" in let Z16 := fresh "Z16" in
  pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs) as Z96; pose proof (zsl_total_in s6a_segs _ _ _ _ _ Zs) as Z16;
  unfold cell in C16, C40, C48, Z96, Z16;
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

Local Ltac open_fs HDI HSPL HFR :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _);
  pose proof HSPL as HSPL0;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L96 & L104 & L112 & L120 & L160 & L168 & L176 & L184 & L192 & L200 & L208 & L216 & L224);
  unfold cell in L96, L104, L112, L120, L160, L168, L176, L184, L192, L200, L208, L216, L224;
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).

Local Ltac pb_step D D' Pk c v :=
  pose proof (DflA6a_H.DI_pbyteT ROM mem S p zp ds flush ra sp K HA _ _ _ (PB + Pk) c v D
                ltac:(rewrite ?DflA6a_H.pending_putT; lia) ltac:(rewrite ?DflA6a_H.pending_putT; lia)
                ltac:(rewrite ?DflA6a_H.pending_putT; lia)) as D'.
Local Ltac af_step G G' X Pk c v :=
  pose proof (DflA6a_H.AF_pbyteT ROM mem S p zp ds flush ra sp K HA _ (ds_strm X) (PB + Pk) v c G
                ltac:(lia) ltac:(lia) ltac:(lia)) as G'.
Local Ltac fr_step Fr Sp Fr' Sp' Pk c v :=
  destruct (DflA6a_H.frame_pbyteT ROM mem S p zp ds flush ra sp K HA _ (PB + Pk) v c _ ltac:(lia) ltac:(lia) Fr Sp)
    as (Fr' & Sp').

(** * flush_pending's return (+0x2b58), wrap 1 or 2: wrap := -wrap, a0 = (pending = 0), to the epilogue *)
Lemma tr_retA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 8 = zw ((S + 48) / 2 ^ 3 + 2147450880) ->
  getr regs 19 = zw (S + 48) -> (ds_wrap Y = 1 \/ ds_wrap Y = 2) -> 0 <= ds_pending Y < 2 ^ 63 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x2b38)) : word) m s6a_rom) (mkst R pc_epiA M s6a_rom)
    /\ DI m1 M (td_post Y) /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M
    /\ getr R 2 = zw SP /\ getr R 10 = zw (if negb (ds_pending (td_post Y) =? 0) then Z_OK else Z_STREAM_END)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  ltac2:(KReplay.run1z (kr_t_DflA6a_K ()) [] "#AmBp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006_S1Ef2f1f0O<g0086S1F!sY>Q1Ef2O8g009JS1G!s>$f3f5O3g00:]S1H!sc,5flush!sI%4O5g00;oS1I!uO%<IS1Jf8g00=JS1KQ!v\$=mS1L!vJ/Mg00>KS1Ng00>gS1OQ15Q1MO2dO3O2g00?JS1Pg00@NS1Q!t9$Q!sh&!s%+1!s+$!wh$RO1S1SO1!t'%T!s,%UO2S1VO1S1WO3Q!tn$Q1Jf9Q!td$!su'1Q!x#%XO1S1YO1S1ZQ1NQ!t`&Z!t`&Q1P!tN4!s%D1!s%O!v7&[O1S1\O1S1]O1S1^!uJ%!s$MS1_!s,%`O1S1a!uo/:!uo-!ze$b!u_-b!u_,g00@kS1cg00AHS1dQ1cp,1S!wF7!u'&eO1S1fO1S1gO1S1hO1S1iO2S1jg00AeS1kQ1M!sf$!sZ,lO2S1mO2S1nQ1`O2S1oO1S1p!u$/;!u$-1Q!wi%qO1S1r!u0-r!wi/jO1S1s!zs$BBS1tQ1Ig00B\S1ug00C:S1vf8O1!sx$3O1!t;&uQ!s='M!z=&DRS1wg00DmS1xg00EIS1yg00EgS1zf9O1!sL$GBS1{Q!s7%Q!u[,^O1S1|O2S1}O2O2f9Q!}pLQ1Ef<f;f:O<Q!tO$G^S1~g00H_S20!zA71!s+11!z84fO1S2!y:122!s,%3!yT424!t2:1Q!sT75!t`=!s/$!t7%!s^56g00J3!u~>O6S27!vL1g00KDS28g00KaS29!sW$!x9&7O1S2:O2S2;f<f;O;!v[%M@S2<!w@N=f<g00NQS2=f;O1g00OkS2>!s2&QCS2?!s2&R[S2@f;O1O?Q1w!y[%g00T3S2Af;O1Q2A!tn&O3!sG/UMS2B!sG%B!sG-!zB$29!s?%!uP'O3O2O2!z#$VjS2CQ!#95$2CQ1B!s%$wg00WDS2DQ20p,3RNGg00XLS2Ep,2fxfB!|M$<!wj-!y-/!yF/!s22qO1S2FO1S2G!wz,H!x99IQ1NO3S2Jf?g00YMS2KO5Q!tQ'1g00Z`f0Q2KO5S2LO4!v+$!{uO@f0g00\5S2Mf>O1!|#$Q!#:jC0O8S2N!sQ$!#:k%0fA!wR&!#:i90O5S2O!wt'=Q1Jf1!#4/&M!u\&PO2Q1WO3S2Q!sO9LQ1RO1!sT&RO2S2S!#6Q$]OS2T!xs%]oS2Ug00^MS2VQ1zQ!uP&1Q1yO2!yv$^jS2Wg00`9S2Xn010!s#$20000!yi/!tJ1l!tE&YO2S2ZQ1JfBQ2YO2!#6Q-!sS'2:!sS&[O2S2\!sS&[O2!z4'!s$,i201MpB0120O2i211R!s3$1O2f0Q1~Q20Q24Q25Q26Q!}k3Q2;f>f=!}G$Q!}BP@f?Q2=f>O1Q2>!s,%?!s,%@!vK$!}-,Q2A!s?%!}%6Q2B!sB%!||7>!||7!twTAf@Q2=f?!tw%!s,$?!s,%@f?!tw4?!tw>?!tw;?!tw5Q!~n7Q!~i-!}9+FQ2JfC!}7$Q!}7XDf0Q2MfB!}2'!|e3E!u=%!|I%!{~/!{a$Q!{\$Q2UQ!{R+B!{R-Q2WQ!{HA!{0%F!{01!zp%F!zp:!zk'!zf-!xAPCfBQ2=fA!xA%!s,$?!s,%@fA!xA4B!xA>B!xA;B!xA5g00aP!|\DDfCf5!#>\&bUS2]!sY/fD!sR'fCO8!sK%c`S2^Q20!sB%fC!xq$g00djS2_fCO1!s5%fAS2`!sM'p!sM,gJS2a!tY+fD!uX$g00hQS2b!sz%g00iUS2c!xw&bfDg00j]S2dp,1pO1Q2;O3!#J=$kjS2e!u}$A!sw&0O1g00lCS2fQ1@O1S2gO3O1S2hQ!sP'fFf1O1Q!s?%!#M6$i221xpB112!xj2!tP$!v21E!v2+D!v2$Q!v,%!s=$fD!{x%2_fD!v$$Q!u{%E!sV&!sC%!uv-!{T'b!sf%Q!ul-EQ!ug3Q!u;/G!u;4!u65!~5MKQ2JfH!~5^I!~5%G!~5;J!~5SG!~5VK!~57K!~5N!xX1G!xX+F!xX/H!xX$G!xX+G!xX/H!sV$G!xX5H!xG+H!xX3H!xXAJ!xXG!tl+I!tl$H!tl+H!tl/I!tl$H!tl5I!t[+I!tl3I!tlAK!tlD!zDMOQ2JfL!zD^M!zD%K!zD;N!zDSK!zDVO!zD7O!zDN!x6$K!x6$J!x6+K!x6/L!x6$K!x65L!w}+L!x63L!x6AN!x6E!tW%L!tW/M!tW$L!tW5M!tF+M!tW3M!tWAO!tWB!yeMSQ2JfP!ye^Q!ye%O!ye;R!yeSO!yeVS!ye7S!yeN_fN!wy/P!wy$O!wy5P!wh+P!wy3P!wyAR!wyC!tK+Q!tK$P!tK5Q!t:+Q!tK3Q!tKAS!tK@!yDMWQ2JfT!yD^U!yD%S!yD;V!yDSS!yDVW!yD7W!yDN!wm$!#;<$R!wm5T!w\+T!wm3T!wmAV!wmA!t62U!s}+U!t63U!t6AW!t6>!x{M[Q2JfX!x{^Y!x{%W!x{;Z!x{SW!x{V[!x{7[!x{N!wX-W!wG+X!wX3X!wXAZ!wX?!sh%Y!sy3Y!syA[!sy<!xQM_Q2Jf\!xQ^]!xQ%[!xQ;^!xQS[!xQV_!xQ7_!xQNbf[!wC3\!wCA^!wC=!sf%]!sfA_!sf:!x%McQ2Jf`!x%^a!x%%_!x%;b!x%S_!x%Vc!x%7c!x%P_!w0Ab!w0:fN!#WhPbfaQ2=f`O1Q2>!s,%?!s,%@f`!#Wh%g00leS2iQ20fbg00mhS2j!tj&!#p-%g00o0S2kg00oOS2l!s8%nS2m!vm$=fa!#op$11@S2n!s:/O7!wO$!t''12RS2o!t''MQ2k!s%$l!#gj$pQ!sw&>!sc%Q!sr&>!sr93XS2q!sr-!se+?!se1?!se-g014^S2r!sj'5iS2s!sj%!va&1SQ2@!sX$6!sV%6oS2t!sV$!sH$!sD'4!sD%88S2u!sA23!sA%9TS2v!wsNcfb!sh'<g01:iS2w!sL$!vl&!v#&!uG&!sQ'5!z'/!}@MhQ2Jfe!}@^f!}@%d!}@;g!}@Sd!}@Vh!}@7h!}@N!yc$dQ!{W3!zT'!yh'=fc!yh/!s5&!zO/eQ!{>0!{1-d!{11d!s`6!{+:!s`0?!s`0r!s`&!zz7d!zz&Q!zu%e!zZ+d!zu&Q2u!s<2!wq%!zkOffe!sc'<Q!zf-d!zf%!s,$!u%$!sL'!zf1!ut+f!vV<e!vV1e!vV3f!vV<!s`0?!s`0r!s`&!vV7e!vV1f!v@+e!vV-!s<1!vVUgff!sc'!vV0e!vV%!s,$!u%$!sL'5!~<WlQ2Jfi!~<^j!~<%h!~<;k!~<Sh!~<Vl!~<7l!~<Sh!yx<g!yx1g!yx3i!yx<h!yx1h!yx3i!yx9h!yx1i!yb+h!yx-!s<1!yxUjfi!sc'!yx0h!yx%!s,$!u%$!sL'5!}N7j!ur<i!ur1i!ur3j!ur9i!ur1j!u\+i!ur-!s<1!urUkfj!sc'!ur0i!ur%!s,$!u%$!sL'5!|jUpQ2Jfm!|j^n!|j%l!|j;o!|jSl!|jVp!|j7p!|jSl!y<<k!y<1k!y<3m!y<9l!y<1m!x~+l!y<-!s<1!y<Unfm!sc'!y<0l!y<%!s,$?!s,%!sL%5!|-0!u6$n!u69m!u61n!tx+m!u6-!s<1!u6Uofn!sc'!u60m!u6%!s,$?!s,%!sL%5!{JStQ2Jfq!{J^r!{J%p!{J;s!{JSp!{JVt!{J7t!{JN!xX$p!xX9o!xX1q!xB+p!xX-!s<1!xXUrfq!sc'!xX0p!xX%!s,$?!s,%!sL%5!zf-!tf$r!tP+q!tf-!s<1!tfUsfr!sc'!tf0q!tf%!s,$?!s,%!sL%5!z>QxQ2Jfu!z>^v!z>%t!z>;w!z>St!z>Vx!z>7x!z>N!x0$t!wr+s!x0-u!s<+t!x0Xvfu!sc'!x00t!x0%!s,$?!s,%!sL%5!yn+ufv!tK+u!tKXwfv!sc'!tK0u!tK%!s,$?!s,%!sL%5!ySO|Q2Jfy!yS^z!yS%x!yS;{!ySSx!ySV|!yS7|!ySNufx!wm+w!wmXzfyQ2@!u~&!wm-x!wm%!s,$?!s,%!sL%5!y8&!t3O{fzQ2@fy!t33y!t3%!s,$?!s,%!sL%5!xxLp+01AQ2Jf}!x{^~!x{%|!x{:p+01@!x~S|!x~U!uB&!y%4!s>&!y+L!waO}f|Q2@f{!wa3|!wa%!s,$?!s,%@!uJ$5g01<;!t0C!$GS'ra!t=/p,2HH!w&%1wQ1xp,1K!sF$O2S2x!s7$2spQ!$Rk$S2y!sO+Q1yp,1SO2S2z!s5$!$Vf;!$R@14O1S2{O1S2|O1S2}O!$K\3~O2S30!tB$S31O2S32!tE'{Q1y!#[~'O2!tG%!#\7+28Q1M!$=f,2S33O2!u4'34!u4/!#QW'!sm,!#Qh&!s[05!s[1q!s[3q!tJ1B!tJ-6!sm-7!sm1!#hV%O2S38!sp'!#hj,2S39!sa+:!sa1s!sa,;!sa'!s:&!wE4[O1S3<O1S3=!vz$3>O1S3?O2S3@!w#&AO2S3B!t1/g01=VS3C!yU$!ua-!s8+Q1cg01>\S3Dg01?<S3EQ1ug01?\S3FQ2@!uz'!ts$GO1S3Hg01A7S3I!sD/S3JO2S3KO2S3L!ue+M!tW/BTS3N!tW-{!tW$!s8'!#Lh$g01CYS3O!t%1PO2S3QO2S3R!t%+SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3Z!#6L%yQ3Z!#5JOFQ2!~v$!$H|]p+01!$I#$p+01B!#5S=!$I,R!sv'!#5VUF!#5V9!$I6N!vk$1wQ32Q3Y!vtPJ!vt&G!vtaH!vt+F!vt>I!vtVF!vtYJ!vt:J!vtM!vk%1wQ34Q3X!vtPN!vt&K!vtaL!vt+J!vt>M!vtVJ!vtYN!vt:N!vtN!vk$1wQ35Q3W!vtPR!vt&O!vtaP!vt+N!vt>Q!vtVN!vtYR!vt:R!vtN!vk$1wQ37Q3V!vtPV!vt&S!vtaT!vt+R!vt>U!vtVR!vtYV!vt:V!vtN!vk$1wQ3:Q3U!vtPZ!vt&W!vtaX!vt+V!vt>Y!vtVV!vtYZ!vt:Z!vtN!vk$1wQ3BQ3T!vtP^!vt&[!vta\!vt+Z!vt>]!vtVZ!vtY^!vt:^!vtN!vk$1wQ3MQ3S!vtPb!vt&_!vta`!vt+^!vt>a!vtV^!vtYb!vt:b!vtNMQ3Sg01E2p!#OfdxQ1yQ1E!#If%Ep,1KO2O2g01FF!t,j!sO'O2S3[Q1x!s6'Q1L!#P$$3\O2S3]!tD$G^!tD^A!tD'g01I4Q!%,^%!uJ%S3^!u[$!s9$!$~:,1Q2|O1S3_O1S3`O2S3aO2S3b!t\$JG!t\c{!vs+g01K]!uSdg01M9S3cQ3^!uN'd!|p$cp,1Sg01NJS3eO2S3f!s=%!#S/+33O2S3g!s='!#RW-S3h!s='!#R9&36O2S3i!s='!#Q^0j!s='!#Q:%g01ONS3kO2S3lQ3!#PE-!#OP$mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3s!#N>$3dQ3s!#3+Ok!#3+%h!#3+`i!#3+'g!#3+=j!#3+Ug!#3+Xk!#3+9k!#3+M!vk$1wQ3fQ3r!vtPo!vt&l!vtam!vt+k!vt>n!vtVk!vtYo!vt:o!vtN!vk$1wQ3gQ3q!vtO23!vt%20!vt`21!vt+o!vt=22!vtVo!vtX23!vt923!vtN!vk$1wQ3hQ3p!vtP7!vt&4!vta5!vt'23!vt>6!vtU!%6C$!vtU7!vt:7!vtN!vk$1wQ3iQ3o!vtP;!vt&8!vta9!vt+7!vt>:!vtV7!vtY;!vt:;!vtN!vk$1wQ3jQ3n!vtP?!vt&<!vta=!vt+;!vt>>!vtV;!vtY?!vt:?!vtN!vk$1wQ3lQ3m!vtPC!vt&@!vtaA!vt+?!vt>B!vtV?!vtYC!vt:C!vtN!vk$1Ng01PVS3tp-0p-0!#j\$Q2S3!s-$RS3vO1g01R>S3wQ!s3'^S3xQ1uf1O2S3yg01S<S3zQ1u!sE$SZS3{g01T>S3|!s;'TiS3}g01UHS3~Q3~g01UhS40g01VHS41Q!sQ&Q3}Q!sG$Q!sB%lS42!sB:WPS43!sB7f3O6S44g01X4S45!se:XXS46!uf%YCS47!s1&fS48Q1uQ13O2S49g01ZIS4:!x&$~O2S4;O3S4<g01ZlS4=Q!sA%1`O2S4>O4g01[SS4?O7O7Q!u19Q!u+:4O6S4@Q!u#9Q!tz$Q4<Q4=g01\3S4A!s7$!tM%MO2S4BQ10Q3_O1O3S4CO4Q4?O7S4D!tZ$2fQ3~O1Q4DO8g01\V!t4+40O2S4Eg01]8f0f2g01]jS4FQ2Tg01^DS4GO2S4HQ1I!s9&df0f2O2Q4GO3dg01_P!tS$yf1O3O4S4Ii234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!z]$6i274__p!s4%7i284__p!zy%8!zd+Q1tQ1wf1!#t9$f0!wc&J!wP$O2Q1wf2Q1xQ4JQ3aO2S4K!s=%!sT$1!sT&L!sB$!$`%,6!s+$7!s+$8f0!sU$!%U?~11!sk:;O1O1S4MO!#{M+4NO1!s$aS4Op,1SO2Q2zp!%/k%i297__arith!wR$9i2:;liafast_de!wv%:Q1xQ30!vL$Q1NQ!#34,Q3u!~u$Q!~}&Q3yQ!~i&Q3{!{09!~K8!|;<4!{xB7!s+$9!{p&3?O2S4PO3S4QQ4=Q4>!{n&!}E>!}&C!so%!|_,R!|_1RO8Q4EQ4I!{T%!{H%!{?%!{7%!{/%!{#C!u0%S!{#4S!w=$!z|03?O2!zyF4O!#~[,Q3;!s4+f4O!to%9!xM-@!xM8!xP5g01_oS4T!sA$xQ1uf2O2S4Uf1g01`MS4V!vg$O4S4W!xyr@!xyIg01`kS4X!s4$!#7s$!%bK%2S4Y!y?&2:O2S4ZO3O3S4[!yAK!#7`85O6S4\!tkB[!y\2]!y\1]!y\Ci2;4__x!#5_$;!yj:!ym'2!#5n+8f1!uc$O2S4^!yt-3!y9$^!yt528f2!sX&!y{9;!z%9!$-A'Q38!%FM+!s>+f9O5!z349!t0%+02A!%TuCp+02!%C:$g01aNS4_p+02EO!%F1$1beS4`Q20!s;$p,1SQ3e!#Cu$!s=,!#^//!sB4o!sB>!#^9,!sB4!#^>,!sB4!$0W&3k!#EQ%!wk%x!#^D+f!zU$a!wE&2!s5%bQ3LO2S4c!$4Q$!|q%dg01d2S4e!t,&Jf4f3O4!wf%S4f!wo+000i2<4len'!wk$<i2=2P!s2%=!vL%e>S4g!tu+!%jt'EO2S4h!s6$!w:$O2S4i!u0$g01fNS4j!w:,!uB-N!uB0k!y$$bQ3RO2S4lQ!th1!t`%!tZ/gjS4m!wf53!vj$m!w'5!s?0!#b+/3!$7x%3QO2S4n!sK&F!$2?,3QO3!tV%!#GH0!s$/!#K%OK!#K%%H!#K%`I!#K%'G!#K%=J!#K%U!%HXU!uN&!#K%7!%H^M!}W%!%H-%!{{+H!}R9H!}R>H!}R>H!}R>H!}R>H!}R;4aQ4cQ4dQ!|v+M!|v1o!{4>Q!|c+HQ4hQ!|J&Q!|E%H!|E/4kQ4lQ!ssBm!v853!s?0!{|9H!{|3!{q+I!{qS!vQ/I!x$9I!x$>I!x$>I!x$>I!x$>I!x$MN!x$1p!x$HI!x$5I!x$6p!x$EI!x$;I!x$;I!x$<J!x$P!#4qOO!#4q%L!#4q`M!#4q'K!#4q=N!#4qUK!#4qXO!#4q9!%O3M!z3+K!{b9L!{b>L!{b>L!{b>L!{b>L!{bMQ!{b1q!{bHL!{b5L!{b6q!{bEL!{b;L!{b;L!{b<M!{bQ!vO/M!wg>M!wg>M!wg>M!wg>M!wgMR!wg1r!wgHM!wg5M!wg6r!wgEM!wg;M!wg;M!wg<N!wgN!#4IOS!#4I%P!#4I`Q!#4I'O!#4I=R!#4IUO!#4IXS!#4I9S!#4IUO!{I>P!{I>P!{I>P!{I>P!{IMU!{I1s!{IHP!{I5P!{I6s!{IEP!{I;P!{I;P!{I<Q!{IO!vM/Q!wI>Q!wI>Q!wI>Q!wIMV!wI1t!wIHQ!wI5Q!wI6t!wIEQ!wI;Q!wI;Q!wI<R!wIL!#3jOW!#3j%T!#3j`U!#3j'S!#3j=V!#3jUS!#3jXW!#3j9W!#3jUS!{'>T!{'>T!{'>T!{'MY!{'1u!{'HT!{'5T!{'6u!{'ET!{';T!{';T!{'<U!{'M!vK/U!w'>U!w'>U!w'MZ!w'1v!w'HU!w'5U!w'6v!w'EU!w';U!w';U!w'<V!w'J!#3-O[!#3-%X!#3-`Y!#3-'W!#3-=Z!#3-UW!#3-X[!#3-9[!#3-UW!ze>X!ze>X!zeM]!ze1w!zeHX!ze5X!ze6w!zeEX!ze;X!ze;X!ze<Y!zeK!vI/Y!ve>Y!veM^!ve1x!veHY!ve5Y!ve6x!veEY!ve;Y!ve;Y!ve<Z!veH!~JP_!~J&\!~Ja]!~J+[!~J>^!~JV[!~JY_!~J:_!~JV[!zG>\!zGMa!zG1y!zGH\!zG5\!zG6y!zGE\!zG;\!zG;\!zG<]!zGI!vG/]!vGMb!vG1z!vGH]!vG5]!vG6z!vGE]!vG;]!vG;]!vG<^!vGF!}fPc!}f&`!}faa!}f+_!}f>b!}fV_!}fYc!}f:c!}fV_!z%Me!z%1{!z%H`!z%5`!z%6{!z%E`!z%;`!z%;`!z%<a!z%Fg01i>!sS$!y9++02`p+02IO5g01jXS4|!#4^&!%3a-9O1S4}O2!%o&&!s%/pO1S4~O1S50O1S51O1S52O1S53O1S54!uA+!t0$kZ!yp$!tN/ap+02JO5Q!tI+b!%5+4RO1S55O1S56O1S57O2S58Q54Q1z!sj$!t,&m!sf$c!t,/bp+0!|;$!t,+cQ1jQ50Q1v!sF$!sa&nC!sE&d!yV+!|O&1SQ2@!s_$O1p+01cO7!ss,d!%2f6hO1S59O1S5:O2Q54g01oL!sk,!t@%20!zE+!t@<d!t@%d!t@/e!t@0!w\$54g0221!s[,!t0&3MS5!%:@_Q2l!%m4'1NQ3tg024dS5<g025OS5=!sG-O!%3,$y!%mm&O2S5>g025gS5?g026LS5@Q1uQ5=Q3DQ1{g026kS5AQ2lQ1yQ4F!|O$yO2S5B!tD,!%nb%!sD&!t%,CO<!$<C3!$6R%!$6M'!$3p@:!t>,Dg027MS5E!s<'!t6,F!$48%!$3|:Q5>f0!$1g$O4i2>7!$>T%!s9$>!vT%Q5<Q5=!%pv+kQ54O1S5G!vR&!uZ&1L!&kv$5HO2S5IQ5?Q!vP1Q5A!v745CQ5GQ5H!v@&!sb%J!v;c5FQ!v'+!sy%K!u~DI!u~,!us%O@g0284S5Lg029;S5Mg029WS5N!#6%$O2S5OQ2lg02:7p,1K!z]%!zB%!zb-O6S5Pg02;JS5Q!#6d%1yQ1yO4S5RO4S5SQ5MQ5O!v;+5PQ!s?%TO2Q!{ie51!x61lQ5!{U,3\O2S5U!wt:!{A$5BQ51Q3\!wj&!sX%V!wjdD!wj,!sy%W!wjDU!wj3!uO051Q!zR'3\!xf&X!uO9!uF%5V!z;&!z0fWQ5EQ!y}FX!u93S5YO@Q5LQ!xu+5!xp-Z!xpi2!xp42!#5G/eO1S5[O2S5\!xxC2Q5[!}d'!sX$]!xxo!sy%^!veD\!xxA2!xx+5[!xx&_!xx:!uF$5]!xxm^!xxJ_!xx5`!xx32!xx,a!xxf!#3f&1!#8#7!~t+!#7B%!}L%b!#7oL!|c&!#7dh!~mFb!xs4!|Z+TQ!|Ih!v8'2!vO92!vO1!z{%c!vOM!z:&!vOj!|DEc!vO5`!vO,!yxf5!vJ45!vE,3\!v@&d!#7;B!v6kW!v6Jd!v6=Z!v6$p+02j!#Q_Smp+02lp+02k!#Q]$!&v9D!s],!&v?Tp+02n!sg$Q2=!sj%1Q2>!s0+?!s0+@!s0&!&o=0!sE+!&o@8!sE+!&oC5!sB+!&vZ3!#UvM3!${g%3!${g`3!${g'2!${g=3!${gU2!${gX3!${g93!${gM!yPIo!xq$!yPX31!w@&=!u_&!yP&o!yP+o!yP+o!yP7o!yPAo!yP>oO!&}+e!xB$!u?$!u:%30!u:'!s0%?!s0+@!s0&!u:4!sE%!u:<!sE%!u:9!sB%!&}GYp+03!%$U%3!%$U`3!%$U'3!%$U=3!%$UU3!%$UX3!%$U93!%$UM!xtS4!t}$!xt&2!xt+2!xt+2!xt+2!xt'2i!#WF$34!#]l+1!&DO9!v+'!&DR+!s8+!&9I,!ss&!&:-8!si4>!si>!&1,8!si4?!si3r!si,!#Z?8!sT$!&%O+!sR$!sI$!sE-!zD$2u!sB8!y[%v!z`R!ta&!sl+!%nn-!s:&!v-,!uM,!sX-!&E63!}z/4!}zA4!}z>4!}zb!%/[%3!%/[`3!%/['3!%/[=3!%/[U3!%/[X3!%/[93!%/[J!#fL$f0!{<,6!|tI5!|t45!|167!|t?6!|t46!si9!|t=6!|t46!|t67!|t<6!|t47!|X/6!|t1!sB4!|tX8!ta&!sl+!|t36!|t+6!|t+6!|t+6O!&O+:!t'$!w7?7!w747!w768!w7?7!w747!w768!w7<7!w748!vs/7!w71!sB4!w7X9!ta&!sl+!w737!w7+7!w7+7!w7+7O!&Hk3!#5'-8!#5'@8!#5'=8!#5'a!%9j%3!%9j`3!%9j'3!%9j=3!%9jU3!%9jX3!%9j93?!#5'[:!{}?9!{}49!{}6;!{}?:!{}4:!{}6;!{}<:!{}4;!{a/:!{}1!sB4!{}X<!ta&!sl+!{}3:!{}+:!{}+:!{}+:O!&Qj8!t%$!vJ?;!vJ4;!vJ6<!vJ<;!vJ4<!v-/;!vJ1!sB4!vJX=!ta&!sl+!vJ3;!vJ+;!vJ+;!vJ+;O!&L+1!#3G-<!#3G@<!#3G=<!#3Ga!%B=%3!%B=`3!%B='3!%B==3!%B=U3!%B=X3!%B=93C!#3G[>!{8?=!{84=!{86?!{8<>!{84?!zt/>!{81!sB4!{8X@!ta&!sl+!{83>!{8+>!{8+>!{8+>O!&T>6!t#$!u]<?!u]4@!uA/?!u]1!sB4!u]XA!ta&!sl+!u]3?!u]+?!u]+?!u]+?O!&O3/!}m/@!}mA@!}m>@!}mbG!}m&D!}maE!}m+C!}m>F!}mVC!}mYG!}m:G!}mT!zK'B!zK<A!zK4C!z//B!zK1!sB4!zKXD!sq$!sl-!zK3B!zK+B!zK+B!zK+BO!&VX4!s}%!tk-C!u/1!sB4!u/X!u4%!sl-!u/3C!u/+C!u/+C!u/+CO!&Qo,!|R/D!|RAD!|R>D!|Rb!%2U%3!%2U`3!%2U'3!%2U=3!%2UU3!%2UX3!%2U93K!|RT!yu'F!yY/E!yu1G!sB/F!yu[H!sq$!sl-!yu3F!yu+F!yu+F!yu+F!yu/!tf%H!tf/G!tf[I!sq$!sl-!tf3G!tf+G!tf+G!tf+GO!&T:'!{[/H!{[AH!{[>H!{[b!%,?%3!%,?`3!%,?'3!%,?=3!%,?U3!%,?X3!%,?93O!{[T!yT$J!yT/I!yT[L!uG$!sl&J!yT6J!yT+J!yT+J!yT+JO!&ZhW!wf$!tM$!sn&K!tH6K!tH+K!tH+K!tH+KO1O5!zt3L!ztAL!zt>L!ztb!%#j%3!%#j`3!%#j'3!%#j=3!%#jU3!%#jX3!%#j93S!ztT!y6ROp+03N!x\&M!y66N!y6+N!y6+N!y6+N!y62!#g<,OO1O2!$PB'!sF0>!sF,!y^9!#Mg,!sM&B!sM2g02;jS5eQ!&U1$!w@+3P!so/1cQ3DQ3EQ1uQ!&V{$!sO'O2O1S5fQ!&Vs$!s<'S5gO2!%KC%!&5K&!s9$1xQ3HQ5f!wJ/!{}3P!{}AP!{}>P!{}b!${}%3!${}`3!${}'3!${}=3!${}U3!${}X3!${}93W!{}S!z]5Q!z]BR!z]IR!z]9Q!zX/R!zXKR!zX,h!zX,!s<$S5i!zX5i!zX,h!zX:!uH-S!uHIS!uHFS!uHKS!uH,j!uH,!s<$S5k!uH5k!uH,jO!|x<T!|xAT!|x>T!|xb!$yo%3!$yo`3!$yo'3!$yo=3!$yoU3!$yoX3!$yo93[!|x`!z6$U!z6IV!z6FV!z6KV!z6,l!z6,!s<$S5m!z65m!z6,l!|V>?!w$'!twCW!twKW!tw,n!tw,!s<$S5o!tw5o!tw,n!|,;X!|,AX!|,>X!|,b!$wR%3!$wR`3!$wR'3!$wR=3!$wRU3!$wRX3!$wR93_!|,`!ye$Y!yeFZ!yeKZ!ye,p!ye,!s<$S5q!ye5q!ye,p!ye2!tN/[!tNK[!tN,r!tN,!s<$S5s!tN5s!tN,r!{39\!{3A\!{3>\!{3b!$tw%3!$tw`3!$tw'3!$tw=3!$twU3!$twX3!$tw93c!{3V!y</]!y<K^!y<,t!y<,!s<$S5u!y<5u!y<,t!y<3!t/8_!t/,v!t/,!+XO$5w!t/5w!t/,v!zC7`!zCA`!zC>`!zCbg!zC&d!zCae!zC+c!zC>f!zCVc!zCYg!zC:g!#6PX!xu8a!xu'!xr,!s9&!xo2!sE+b!sE&!x{%!sx5!sF&!s&$2!sf6c!sfBc!sf,!yz3d!yzAd!yz>d!yzb!&Xm%3!&Xm`3!&Xm'3!&Xm=3!&XmU3!&XmX3!&Xm93k!yzT!xT1e!xTBf!xT=g!xTAg!xT>g!xT5!xk$!+W^:!wY$O5!u#$Q1w!$}3'3jQ1cQ1VQ5:O2S5xQ54!s7$!$~d1bO2S5yQ1mO2S5z!&@d$5{!#[4$!sq41L!&;<0eO1S5|O1S5}O1S5~O1S60O1S61O2S62Q54Q5y!sr:3?O2S63!te/p!%&G%2GO!sg$4!te%65!te%66!teG\O1S67O1S68O1S69O1S6:O2S6;Q54p,1S!skC56O1O1S6<O1S6=O2S6>!s`$!&i,%!sd=TO1S6!uL$@!w3:LQ1gO1S6AO2S6B!uT&C!uT&D!uTG2Q2{O1S6E!z:$!tv$FO2S6G!vf5bO2S6H!t3&I!t3&J!t3C!'<<&S6KO2S6LQ54Q6H!s\@59!sW%MO2S6N!tW,58!tK&O!tK&P!uXF!+hy+S6QO2S6R!y\$8!sa@60!sW%SO2S6T!tP&!w=0:O1S6UO2S6V!{BI!{=$6W!t[,XO2S6Y!uT,6V!uT&Z!uT&[!%1O,!s|23>!sj%\O2S6]Q5!$Ts+!$Hg0!s$/!ts0kQ!}w%!}P4kQ!|u:kQ!|j%!|C4kQ!{p;kQ!{P?kQ!{=%!zf4kQ!z<%!yr4kQ!yU:kQ!y=%!y#4kQ!x]:kQ!xE%!x+4kQ!wZ%!wD1kQ!w+I!#<,N41!#<,%n!#<,`o!#<,'m!#<,<40!#<,UmO!#<,V41!#<,841!%@?M!w?'m!zf;n!zf;n!zf;n!zf<n!zf@n!zf;n!zf;n!zf;n!zf;n!zf;n!zf;n!zf8n!zfK!sq/o!vi;o!vi;o!vi<o!vi@o!vi;o!vi;o!vi;o!vi;o!vi;o!vi;o!vi8o!viH!~OP5!~O%42!~O`43!~O'41!~O>4!~OU!sv$!~OV5!~O:5!~OU41!zK:42!zK:42!zK;42!zK?42!zK:42!zK:42!zK:42!zK:42!zK:42!zK:42!zK742!zKI!so/3!vN;3!vN<3!vN@3!vN;3!vN;3!vN;3!vN;3!vN;3!vN;3!vN83!vNF!}qP9!}q&6!}qa7!}q+5!}q>8!}qV5!}qY9!}q:9!}qV5!z0;6!z0<6!z0@6!z0;6!z0;6!z0;6!z0;6!z0;6!z0;6!z086!z0G!sm/7!v3<7!v3@7!v3;7!v3;7!v3;7!v3;7!v3;7!v3;7!v387!v3D!};P=!};&:!};a;!};+9!};><!};V9!};Y=!};:=!};V9!ym<:!ym@:!ym;:!ym;:!ym;:!ym;:!ym;:!ym;:!ym8:!ymE!sk/;!uo@;!uo;;!uo;;!uo;;!uo;;!uo;;!uo;;!uo8;!uoB!|\PA!|\&>!|\a?!|\+=!|\>@!|\V=!|\Y!'us94A!|\V=!yQ@>!yQ;>!yQ;>!yQ;>!yQ;>!yQ;>!yQ;>!yQ8>!yQC!si/?!uO;?!uO;?!uO;?!uO;?!uO;?!uO;?!uO8?!uO@!{xPE!{x&B!{xaC!{x+A!{x>D!{xVA!{xYE!{x:E!{xVA!y1;B!y1;B!y1;B!y1;B!y1;B!y1;B!y18B!y1A!sg/C!u4;C!u4;C!u4;C!u4;C!u4;C!u48C!u4>!{=PI!{=&F!{=aG!{=+E!{=>H!{=VE!{=YI!{=:I!{=VE!xn;F!xn;F!xn;F!xn;F!xn;F!xn8F!xn?!se/G!tq;G!tq;G!tq;G!tq;G!tq8G!tq<!z_PM!z_&J!z_aK!z_+I!z_>L!z_VI!z_YM!z_:M!z_VI!xS;J!xS;J!xS;J!xS;J!xS8J!xS=!sc/K!tV;K!tV;K!tV;K!tV8K!tV:!z%PQ!z%&N!z%aO!z%+M!z%>P!z%VM!z%YQ!z%:Q!z%VM!x8;N!x8;N!x8;N!x88N!x8;!sa/O!t;;O!t;;O!t;8O!t;8!yKPU!yK&R!yKaS!yK+Q!yK>T!yKVQ!yKYU!yK:U!yKVQ!wu;R!wu;R!wu8R!wu9!s_/S!sx;S!sx8S!sx6!xmPY!xm&V!xmaW!xm+U!xm>X!xmVU!xmYY!xm:Y!xmVU!wZ;V!wZ8V!wZ7!s]/W!s]8W!s]4!x7P]!x7&Z!x7a[!x7+Y!x7>\!x7VY!x7Y]!x7:]!x7VY!w?8Z!w?4!wU%!uh&!v4$!t@$!tn%!s^+\Q1cQ4h!$4z35O!$6T,^O2S6_!&<W$=8S6`Q1<!u8&^!,o,,3O!,o,%6!'D\$5!t8>6<!t%%bO2S6c!uF$!s|7b!sw&d!swD!u1+1q!u1/eO2S6f!t-;5H!t-&g!t-G!,u2&S6hO2S6i!u+<Z!s|&j!u+NY!u+/kO2S6l!t-<r!t-&m!t-K2!t-2nO2S6o!t-<L!xn$!t3&p!u;N1!-+V$6!wI0rO2S6s!t;>1S!t;+t!uHM!t31uO2S6v!t3>6E!t3+w!uHN9!t3/xO2S6y!t3>2|!t3+z!t3A4MO1S6{O2S6|!sw;6A!sr&}!u#K]!tz,~O2S70!tz?1!tz'71!}eE!$C7$72O2S73!yO?}!s|+4!s|&!w&C3<O1S7!#3w'S76O2S77!x:?W!t3+8!t3%!#67&!s$1!#9rO!+8?%4!+8?`4!+8?'4!+8?=4!+8?U4!+8?X4!+8?94b!#9rU^Q6_!w^3`Q!#8=7_Q!#7}4aQ!#7o7_Q!#7H4aQ!#7:7_Q!#6u4aQ!#6g7_Q!#6@4aQ!#627_Q!#5c4aQ!#5P7_Q!#4y4aQ!#4f7_Q!#4?4aQ!#4+7_Q!#3]4aQ!#3J7_Q!#374aQ!#3%7_Q!~_5aQ!~L8_Q!~45aQ!}y5_Q!}O5aQ!}<B!t7/`!y,6b!y,9`!y,6b!y,9`!y,6b!y,9`!y,6b!y,9`!y,6b!y,9`!y,6b!y,9`!y,6b!y,9`!y,6b!y,9`!y,6b!y,9`!y,6b!y,9`!y,6b!y,6`!y,6b!y,@!#7AOf!#7A%c!#7A`d!#7A'b!#7A=e!#7AUb!#7AXf!#7A9f!#7AUb!|g6d!|g9c!|g6e!|g9c!|g6e!|g9c!|g6e!|g9c!|g6e!|g9c!|g6e!|g9c!|g6e!|g9c!|g6e!|g9c!|g6e!|g9c!|g6e!|g9c!|g6e!|g6c!|g6e!|gA!t5/d!xX6f!xX9d!xX6f!xX9d!xX6f!xX9d!xX6f!xX9d!xX6f!xX9d!xX6f!xX9d!xX6f!xX9d!xX6f!xX9d!xX6f!xX9d!xX6f!xX6d!xX6f!xX>!#6?Oj!#6?%g!#6?`h!#6?'f!#6?=i!#6?Uf!#6?Xj!#6?9j!#6?Uf!|:6h!|:9g!|:6i!|:9g!|:6i!|:9g!|:6i!|:9g!|:6i!|:9g!|:6i!|:9g!|:6i!|:9g!|:6i!|:9g!|:6i!|:9g!|:6i!|:6g!|:6i!|:?!t3/h!x'6j!x'9h!x'6j!x'9h!x'6j!x'9h!x'6j!x'9h!x'6j!x'9h!x'6j!x'9h!x'6j!x'9h!x'6j!x'9h!x'6j!x'6h!x'6j!x'<!#5=On!#5=%k!#5=`l!#5='j!#5==m!#5=Uj!#5=Xn!#5=9n!#5=Uj!{e6l!{e9k!{e6m!{e9k!{e6m!{e9k!{e6m!{e9k!{e6m!{e9k!{e6m!{e9k!{e6m!{e9k!{e6m!{e9k!{e6m!{e6k!{e6m!{e=!t1/l!wV6n!wV9l!wV6n!wV9l!wV6n!wV9l!wV6n!wV9l!wV6n!wV9l!wV6n!wV9l!wV6n!wV9l!wV6n!wV6l!wV6n!wV:!#4;N52!#4;%o!#4;_50!#4;'n!#4;<51!#4;Un!#4;W52!#4;852!#4;Un!{8550!{89o!{8551!{89o!{8551!{89o!{8551!{89o!{8551!{89o!{8551!{89o!{8551!{89o!{8551!{86o!{8551!{8;!t/-50!w%62!w%850!w%62!w%850!w%62!w%850!w%62!w%850!w%62!w%850!w%62!w%850!w%62!w%550!w%62!w%8!#39O6!#39$53!#39`4!#39&52!#39=5!#39T!sv$!#39U6!#3996!#39T52!zc64!zc93!zc65!zc93!zc65!zc93!zc65!zc93!zc65!zc93!zc65!zc93!zc65!zc63!zc65!zc9!t,/4!vT66!vT94!vT66!vT94!vT66!vT94!vT66!vT94!vT66!vT94!vT66!vT64!vT66!vT6!~7P:!~7&7!~7a8!~7+6!~7>9!~7V6!~7Y:!~7::!~7V6!z668!z697!z669!z697!z669!z697!z669!z697!z669!z697!z669!z667!z669!z67!t'/8!v#6:!v#98!v#6:!v#98!v#6:!v#98!v#6:!v#98!v#6:!v#68!v#6:!v#4!}5P>!}5&;!}5a<!}5+:!}5>=!}5V:!}5Y>!}5:>!}5V:!ya6<!ya9;!ya6=!ya9;!ya6=!ya9;!ya6=!ya9;!ya6=!ya6;!ya6=!ya5!t%/<!uR6>!uR9<!uR6>!uR9<!uR6>!uR9<!uR6>!uR6<!uR6>!uR2!|3PB!|3&?!|3a@!|3+>!|3>A!|3V>!|3YB!|3:B!|3V>!y46@!y49?!y46A!y49?!y46A!y49?!y46A!y46?!y46A!y43!t#/@!t}6B!t}9@!t}6B!t}9@!t}6B!t}6@!t}6B!t}0!{1P!,iL%5!,iL`5!,iL'5!,iL=5!,iLU5!,iLX5!,iL95F!{1VB!x_6D!x_9C!x_6E!x_9C!x_6E!x_6C!x_6E!x_1!s}/D!tP6F!tP9D!tP6F!tP6D!tP6F!tP-!z/P!,l_%5!,l_`5!,l_'5!,l_=5!,l_U5!,l_X5!,l_95J!z/VF!x26H!x29G!x26I!x26G!x26I!x2/!s{/H!s{6J!s{6H!s{6J!s{+!y,P!,np%5!,np`5!,np'5!,np=5!,npU5!,npX5!,np95N!y,VJ!w]6L!w]6K!w]6M!w]+g02=bS79Q1u!'u'$5KO1!ug$!wuN!,oq%5!,oq`5!,oq'5!,oq=5!,oqLf2!whU!,od95!,odJi2?1z!s3$?Q!'mI%!t2$2Tg02>@S7:f1f0!,6\%Q1{!+yI%7;!%zx$Q1{!sF%S7<!s]%Q7:!sJ%!sX$!sL%S7=Q7;!sF,3!,7V'!sF%g02>]!sn%f0n20!uo'1!up$000i2@1m!tt$@i2A1n!s1$A!u#&7=pB112@!s+$Af0Q1y!'zS$5LO!'b_&!uQ&!s%&g02?=S7>Q3vg02?]S7?g02@IS7@!sD%A2S7A!s1&[!s-%B<S7B!'uE&7Cg02BZS7D!x'$!'x$&S7EO3Q!s;&lO2S7FO3g02CCS7GO2S7HQ!tC$Q!s/~!s/I!'^,%O3!s$A!'^M+!zd$!s+5!,1%$5O2S7If5Q!,0|+7J!s5/f5!sV03O2S7K!sG/O4f!t32U!sf>4O2S7L!t>1MO4O4!,2@Z!,1~E8!xC${O2S7NQ4;O3S7OQ4=!,21&9O2S7P!'a7'!swE7PQ4PO3S7QQ4=Q7N!,2L+!,1;&!u:sg02CoS7R!uE,1RO2S7S!s4'XO2S7TO3S7UQ!s-%V!tj$!uMI!u?&U!u?~uQ!t`&N!t`IO!t`S!+%?EUO2S7WQ5EQ7T!tT'!wxw9g02DRS7XQ!+&:,!sXAQ7XQ4B!ud5!'ukF9!s]'8!s$'!,?+E;i2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__x!sV%DQ!#7$0Q1tQ!,3i$3!,F|$7Yf4O!,8D&4!&18$7Zf3O2O2!sS+Q1Q!#92$S7[f2O2f5!sY+5!sY&\Q7[!sZ44!#3x$]!s,%^!s]0!tL%_Q7]!s]%{Q1U!tY%tQ1IQ1uf!/n6$!'W-%!s8'MO3!sT&yf5O!,:4+!s+;!,:L0B!s+$C!s+$Df0!$w3'!#?Z$!#?L'v!#?B%p+02Up+02Wp+02Yp+03\p+05EO:!'me$!s+$:O3i2E1H!s3$E!#<\'!#;U+KO!#=,&Q79Q2TQ4GQ2!-#%O5!&od%5!&od&!s@%!/f9%!/l=1!s+22Q!/kn97`!$ki%af!/kS%7bO4S7c!#BrVQf0Q2TQ1Cf2g02E9S7dp+05Og02FRS7e!v%&!&kH%S7f!s4$!#BI1!#CQ:!&qEO!t5&!#CYT!&q@95!&q@6S7g!#C\8F1b!s3$F!#A77!s%,!#>P%?Q7@!s5$!}_$5!t$$h!s:1!vM$iQ7FO3O3Q!#@^$j!sf'!s/[!#?n9!#?^C!#>7%f8!#>P%8O2S7kO4f8Q7LO4f2!sN:6O2S7l!#?V6!sO+7IO4f3!#@t57O2S7mf8!#?},!s2-!#?eG!#7/A!#?5+gO2S7n!#9VJ!#@ME9Q7nO3Q7X!s7'Y!t9'1!#FS'oO3S7p!#:s~!#B%,3<O2S7q!#B%%r!ur-qO2S7s!#B%Ns!#B%%tQ4=Q7q!#;H'S7u!u=}!#B#-5|O2!u5'fO2S7vO3S7wQ!s-%x!te$!uHI!u:&w!u:-y!#B#wx!vJ0!sSBr!tc4z!zS`!#Aw%v!sw&S7{!#@;H49!tW$p!#@;3!#@=H!#@5$!#@,$!#?}$i2G4__x!sF%Gi2H4__x!,R#$Hi2I4__x8!s4$!&U9$!s%8xQ1y!~{%|!#>^$Q1cf1f8O2!,MY$3!#7s$!#A#&7!#?Y%}!sH%!s:$8!#@L%~f7O2O2S80!#@N/7f6O2S81f6O2f9!s\+9!s\%82Q81!s]%3!s]08!td$84f7!s]2!tO$85Q84!s]%6!#A,%8O2S87Q1xf6!tx$f8!#9S$!#@jA!#@pC!s+$G!s+$H!s+$If0!&R&'5!-I-$!#A983J!&R>7!sZ%O2!+Nv$Yp+01]!#A[6O>!#AV-Q1x!sq6L!sq'Q3KO2g02Fo!#=T%M!#=T%g02GQS88!xL'!sC/3!#>'+!sU'S89O2!s=,N!s=&Q2TQ!sj2O!sj+!#BaM!'&H%5!'&H%7bO4S8:!#AbVUf0Q!#AU$SQ!#AP'!&{v&<S8;!#A=9VO3S8<!#A@Ff3!uX$!#Gg&!#A5G!'&P95!'&P+S8=O!#]k?f1!w,0P!w,&S8>!#IL'!ud&QO!0;w,S8?!sC5MO3S8@!whPX!wh&U!wh/A!whWV!wh+T!wh,T!wh,B!wh:WO3S8C!wh?!uk'1S8DO3S8E!wP6X!wP:X!wP-F!wPAp+05H!vs0R!w81Gg02H4S8H!sH,S!#fO$1IQ1?Q3w!/|h$8IO1S8Jg02HPS8K!#gR%UQ1sQ50O4g02IPS8LQ8Ig02J2S8MQ50f!+`$$!#QU$?S8Np!+_X$!tM%f0O6S8OQ1IQ8JQ!sz+T!sz'S8PQ!sx$Q!ss$!u++!sy$S8QQ!u'&z!w[&!u'&!sr/VQ1PQ58O1S8RQ54O4!sw-4!tl1p!+^q$yf3O6S8S!sp3UQ!sh6!#Jz$!t\$Tg02JoS8Ug02KPS8Vg02LXS8W!tX'g02M^S8Xp+05Yg02NbS8YQ!#Ix$1up,1S!s0%Q1V!s9'!%{0$!s=&!#7F&Q3uQ1u!#I%+S8Zg02O?S8[O3S8\g02PFS8]g02QIS8^O4S8_O3S8`g02RMS8ag02SUS8bg02T]S8cg02UeS8dQ2k!s%f5GO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|g02VmS8}Q1iO1O2S8~Q1lO2S90Q1`!tl$lO1Q8}Q1yO1O4S91Q7>Q!wp$X5S92g02Y=S93g02Y]!sN'!sV/4!sV%Q8aQ8|Q1iQ50!sE$!~%+95O4S96!sM&92Q!ss$ZOS97!sv+!sJ%8!sJ'4!tR+[AS99g02\IS9:Q!wU%!uP$9;O1S9<Q6MQ6SO3S9=Q9:Q8|Q57Q1LQ5~O1S9>O3S9?O2S9@!tt,!s[%54Q8cQ8b!s+$|Q8}Q57!v?$9A!v?&B!tl$`O1S9CO2S9DO4S9E!tq'9Q9:Q9BQ1`!ua$1Q!0On%9FO3S9GQ!tE%H!tE-B!w7:I!v8,4Gg02]O!w,7J!u71QQ54Q9AO4S9K!wG057!uQ$!s_,LQ3uQ8VO1O3S9MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9!vf$TO3S9UO3S9VO3S9Wg02^AS9X!}i'!}K$2~Q1jp+03;!,uc'Q1!,{/W2!#HvT!#QJ%!#aS&S9YQ44O7S9Z!#H~'9Y!,ygHS9[!,ru&!&tb%f0O2S9\f!xy$]!s:&!s3$^!#E'37S9_f0Q3!#DM$+04BO3!#Ca-S9`!#X7%!+[$f;!#M+'!+NG9!-}@%~O2!+NO&!s+$>S9a!#Yf+!wiVD!#LuI<!w]$!-0A$BQ10Q68O1O3!#M,'!wWAS9b!s`$KQ1xQ4L!-Uy+!sl$!#Ih-!sS$cf0!w<&3GO2!w<1d!ueH!z9W!#OQ$!-&-11iO2S9eO3S9f!zR+g!soA9f!xB$<!#j6+!v;@!z`+f0!,zQ$!tB%hO2S9iQ1{Q9hQ4J!vD&126!v;%O1!v61jO:Q2CQ8IQ8I!#B8%!#=d-WQ1PQ1cg02_VS9kQ!#=,$ZQ8\Q8]Q8^O4S9lQ90O2!,{i$!+9l'!#>>&!|J%m!#h`&g02`ZS9nf0O1Q9kQ9l!#4F'2O3S9oO2i2J2bs!uZ$JO2eQ!#>X+Q8_Q91O4eS9pQ8UQ8VQ8`Q94Q9VQ5B!#CC%9kQ8_!s{,S9qQ9qO3eS9r!sq34!sq$s!sq-6Q9Ug02aWS9t!#AP+j!#B3,!#Br'1Q!$'b%!s>'u!#Dl&!#C;'!#Ag%!~NhFQ!#po0!~N;!tQ/!#F=+!~[1g02beS9!sN-!|f$28Q1bQ3DQ50O1S9vO2O2S9wO2g02cES9x!sV+9w!uJK!#7q[!#sRI!+tF%!#3g,1:!#:u$y!|UD!#8-'!#GW+!+bZ-!v3%6UO2S9zO2!#6@2O3O6S9{O8!|MF!{P'|O2S9|!}_$O1Q50O4Q9mO3S9}!z{'!|#/95!#L&$!{q<6O4e!z{-8Q9TQ4Fg02chS9~g02dNO2S:0!~k$q!|$&!s|$!sr58!sr14Q9SQ!|%0@Q9R!#ki5!#k]74~O2S:1!s:02pO2S:2!#k]/:3!sf&!s/8!#k9'S:4!#k4I7Lf4!$&J,:5!s5/f2!sA/6!#jv+!#jp%4!sk'K!s\/!$'4~!#iT$;O3S:7!$$OS4Y!#cl+:8!#ge~!s2$9Q7NO3S:!s-':!u#T:9!u#-;!u#w!tc%!v7+!sSB7!tc4<!#gRf!$'y&S:=!#A[+!wDfWO3S:>!#?F%6SO2O3S:?!#?b,!-<Q&57O2S:@!#BD'!zFK!sc$9>O2S:AO3!t#,!tC,M!tC%!$'@+S:C!#iMZQ!#3L-!#g3$4Lf3!#f{'3Q3?O2f1O!$%Z21f3O2S:Df3O2!$&i&7ZQ:D!sP4!sE$S:Ef4O2!t$'7YQ:EO!$%w+5O2S:F!$&c0!$/b$:G!w+$S:H!$&^$!vu%I!$&p,9>O2Q1cQ:G!v9$S:JO!#hT@!#hH7!$&40!,-r,+02^p!,<?&bp+03eO8!#CD-!u+,!#8%%<O2S:K!u,$!s<,8|O2S:L!u6&M!u6'Q:L!x[&N!s4$K!xM%!#8j6@!#8j0EQ9QQ!#AV,!&68&Q6Pfx!#AL%6!-QQ$I!s2%!#AB+S:O!,$y%6PO2S:PQ9!sS%!#?h14O1S:QO2O2S:RO2S:SQ9xQ6PQ:Rg02e4S:TQ58!'6^$:U!01r&uQ1b!#do$:VO1S:W!s<&58Q1c!t+&!'5j%!s_$XO2Q9u!s6,Y!#]|$1000S:Zg02eUS:[!sF,\!#Mf%!s4%]!#?#+:Y!yg%:Y!sB$!xs'S:^g02f<S:_!sk,`!sk$!tv$2S:a!sk$!s7$!sk%x!sk$y!sk/bg02fcS:c!sk,dQ:V!uS&:X!ui$!sS'eg02gIS:f!sS,g!sS-YQ58!sS,h!sd$!s=$1uf5Q4FQ9~g02goS:i!u`'O2Q:]eS:jO1S:kQ1wQ9\Q1{f0!sD&S:l!#UH'!-G7,!#>cB8gO2S:m!s:1fO2S:n!s:1eO2S:o!s:&:2g02hP!#Ji$i!#HP$bO!#?=$S:pO3S:q!#>k%!#?I$r!tL:hO2S:s!s:'A!s+$CQ:nO3S:t!$,#04O2S:u!s:'i!tX'1Q!t>%v!$+;'!t@%w!t@3!t5+!t#,h!sb$!s[-x!#A-&r!s/4!sA+w!sA3!t0,!ve'!vZ,E!t03y!sm4x!smE!um5!v2&0O2S:z!ux&{!ux2|!t0'|!u:=y!$Hif!#C@%6!$/r$6!sC82Q7l!sC%!#CY+f!st77I!sK/!s23!#DI&!sn0O4S:}!#]f}!$':$}O2S:~!#?=&;!#A;B~!,7c+!~^$;1!#=F+;2!#@qB!s=9g02ibS;3!u@U;1Q7XQ5D!tR'6S;4!#\'I!#A7$vQ:@O3S;5!$22,X!t$&49O3Q:~O3S;6!t/'8S;!$22}7v!#I#$;8!wg,6qO2S;9!#BMM;9!$2#$;!#Gl$v!wg-;!#I@~!s+$NQ7SO3S;<!s-&=Q4=Q!u5J!u#%;!#]:+S;>!u#w!tc%!v7+!sSB8!tc4?!#I@_!u\%!-[{+;@!sua8!su2A!#K-fS!su+B!suD!#c]V:!s+$OO2S;C!v~0!tlBN!uc2DO7S;E!tqw!#5{$!zx+S;F!-a`:8O6S;G!$>&E!tT\!$81+;H!tT;9O6S;I!$Qf-!#8h\!#h='>O3S;J!tK+K!zIBJ!#^n0<O3S;L!|G-M!$9a-!$9kb!s+$G!s+$!-db7!s%/!#pz&5O2S;NQ1{f5!#ET'Vg02jFS;O!#F6%;P!#FM&I!#IO'f2O2S;Qf7O2S;R!#Fa';S!#M<%7_f6!#Nz'6!$9G$;Tf5!#PD35f4O2S;Uf4O2f7!sY+7!sY&VQ;U!sZ46!u,%W!s,%X!s]'7}Q;W!sS%xQ8!-fU$S;Y!s4$5!s4&ZQ8!/mj$xQ4OQ1Qf:f9!sY&f:!sJ&[O2!v?,=O2S;\f?!s:%;\fA!sD-Q1cf;!'XZ$;]!#KZ$;]!/GA,;O1O2S;^O!$;5L!s+A!$;SH!-i'+31Q3Af3!$;L8f4f2f9p+02fp+02hp+02jp+03Np!+A6&mp+03np+046p+04JOC!#Rp-i2K2H!#e}$Ki2L1r!s1$Li2M1q!s1$Mi2N2H!{%%Ni2O2H!#s-$Oi2P2H!#p&$P!sf%!s+$EO3O6!#fbN9<O2S;_!#SS$1!$//$!#oe+!#f_1D!#f_AE!#T#0HQ9Pg02jcS;`!#|a%!#|h&58!#RC$!s6$9>O2S;ap+03[!s'$!#uR~!#uR-!#C/$b!#4;'c!#4;Ab!#uG`5!~J$dO2S;e!{P$d!#uGD;f!v'H;c!tZE;e!t6?g!w;I!#C<D49Q:AO3S;h!w2$!#<t+!vJDx!vE%9>O2!v7$!t}?iO<!#\=3BO2S;jQ9FO2Q!#\#&!#[t$;j!-u$%!zs6H!zs1IQ9OQ!$+Y458!$+Y$9`Q9aQ9dQ;f!#z$G!|I'BO!#yh5!|w$9o!|`>I!tk1JQ9NQ!#xg4J!sL1KQ9M!#^//!&ft%Q58ft!#^/%5!$Rr$!#\]%!#^/,;k!xwe;bQ7XQ!|g+!xiF!tV$;dQ;dO3!xe?l!#^>%:RO2S;mQ9x!s4%!$+K_!#3O89Y!{TB!$+Z31^O1O3S;!$[e&S;oO7S;p!#Ave!#4S,q!#4SF!#AZ,!$-3C;r!wI$!#^e$xQ4J!0'$$;sO2S;t!#=A/1!#4r%uO2S;vQ1{Q;uQ!#=41!sy$w!$-Y'4B!$-Y0!#:?L;_Q6Q!#:4EA!#:4AK!|+1!$8['!|1/!,|;%yQ1yf0!$%`&y!zY,1y!$%VqD!#Vd/!$%VByQ1y!$%L2S;xQ9!sB$:RO2Q9!#fW$R!$$x~!$$x$D!#MnG!$7X$!zF-!$$eEyO!,mi&!yj%!$$P4!#@iI|!zf$!yP0!#6e?LO4eg02l>S;y!y>%O2O6!s$1S;z!s1'g02l_S;{!sj/!$@O%1Q9WO3O4S;|eQ;|g02mfS;}!s{$!tB'WQ9lO3S;~!s['L!s/'!$@V&!$@y'!$AP+!$A}&!$B]+!$CV&!$EU'!$Dk+6!sA41!{\'O3O3S<0!#c>4S<1O3S<2f0O4Q!uR+WQ9lQ<2O4S<3eQ<3g02o4S<4!zX$=!$Q-%[Q2PO2S<5Q!1o]$w!sD26jO2S<6Q1aO3S<7!sG6dO2S<8Q1pO3S<9!sG6mO2S<:Q1sO3S<;Q3tO2S<<O2S<=!$R'$RQ<4Q<7Q<=p+05Q!s4$9Q<<p+05P!s4$;Q3tp+05OQ1N!#d;$!%8l%!t8$<5Q1PQ!$8A'[!$8A-<>Q9<O2!$Xf0<6!sW&<>Q9C!sD48!sD,8cQ90!sJ$S<?!sO4:!sO-~!sD&3!+?r%O2S<@eQ<@eg02oOS<AQ<>!tm%7>Q5NQ1ug030WS<BO2S<CQ!,~^$<BQ1MQ9<O!xm$!s=0ZQ9C!s=6bQ<?!s=6rQ8~O4Q3uQ<C!$Ph,<DO3S<EeS<FQ<EQ<!ve$2zQ1{p,!0B'5!s%~!s%Q!/FZd!s$GS<GO1S<HO2S<IO2S<J!x\$!#5<'VO2S<KQ1{Q1VQ!sM%LO2S<!0?#$wQ3[!vg$!$U;%5[O2S<NO2S<O!sG';Q1{!$UN+!si%!}7$Q!|#&RO2S<SO2Q<4Q2zQ<I!#8d%9[Q!$H}1E!$H}0!$L9y4Q;oO7S<T!#jhI9!#m%+!uT%!%2I&S<V!$LDI<W!$LD'f1Q;sO2S<XQ1{f!vO'Y!#Uj37S<Zf0!/K|%!v;6O4Q<4Q<MQ<S!s/$KQ<L!vO01!#y13:2!#u6+!$8X,!$8:,<[!#s78!#rl'!s6&U!$7u-!#rp$!$8''<\!w_C!#eJx!#e?$!$1i+S!$1:'S<]Q4@O7S<^!xaI!#?B$:!/GB&S<_!#`UO7!#`4,{Q1Uf1O2S<`!}+&!#]?$1f2O2S<a!$0'$S<b!}G'Qf2!$/i$<c!#\T3!/Ec1f0Q3bp!0P{&p+03hp!+AB%!|T~!|T+!#X'E!#KD'O7S<d!wCI:>Q5EQ!|s+!|pKe!|p/!#X5$}!#:R$f!wL$Qf1!vv&g!}&$!}#7hf0Q2x!vl'4I!}$8OQ<RQ<4Q3[Q<N!#4y2]!+Ep'!+Ix$!wO~!wOP!-,U'!%=GJ!#5L$!-#S'!wLKi!wL43\!#eg${f!-,$$!w>7jf0Q3[!vY>!wA&QQ3t!wA$;Q<P!wA3A!#dE++041!wB~!wBMQ!{k2!wB+!#90Lk!vp1Q4S!{?&Q!#9'8lf0!/XE-!v&6O4!#EJ2!#>L%g031_S<m!#EL%\!#EL/nQ8{O2S<o!#M,$<o!|T$!#j\%!#?5&<mQ<nQ9;O2S<p!sO&p!sO=2kQ9;O1S<qO2S<r!sW&r!y>$!sW;<qO1S<sO2S<t!sW&t!t0'!#F$-ueQ<ueg032cS<vQ<n!#E{%5@Q1uO2S<wQ5Q!-1,%8{Q<HO4S<xQ7>Q!s@/9;!s@&y!s@3<qQ5[O4S<z!s@4s!sZ&{Q3uQ<wO1S<|!#F,+}O2S<~eS=0Q<~!zV%eQ3teS=1g033lS=2!wG&]!wG-Q<|O2S=3eS=4Q=3Q<4g0355S=5!#M2%[!s[&^!w|/=6Q5Qg036=S=7Q2TQ9:Q!$n#$9FO3S=8Q93O4S=9O4S=:Q1wQ!sv-!sc$Q!s^&?!sP&;O4S=<!sP?=!sP&=O4S=>!sP?G!sP&?O4S=@!sP?:!$o1%9>O3S=AQ4GO4S=BO4S=C!#E<$=DO2S=EO2S=F!#EA$!#<>%oO2S=G!#er%1n!#eg$;^O2S=Hg037CS=I!%'s2!+mt%S=JO1S=K!sq&3DQ=J!s>%LQ=IQ3GO1S=M!sD'HO2S=Ng037hS=O!+Ob'=P!sG&58O2S=Q!tf'!sB$R!s4&6O!#>&0S=SQ=OQ!+S$&=T!sN'BO2Q!s\,C!s\3Ug038YS=VQ1M!$pD$=W!$Am&MO2S=X!tM'l!#X+'!t0%Y!so1Z!sN'!s\$[Q3tg039AS=\!t$%f1O3pB!%^s$Q2HapB012QS=]Q!sS$Q=R!#4J,QS=^Q!tb&!{+$_Q!tW,|!tW,}!uE3`!st'!tD%|!tD,!t>'a!sH&!ss&!sh/!sF$b!tF&3`O2S=c!tF,3`!tF+!/`~/!tF$d!tF03`!tF5e!tF0!/ah1QS=f!x,$!+Z]%=g!ww'4!x,0!%O81S=h!s\$!+S]%=i!sN'V!s\0Z!s\3jQ=OQ!+]X&=k!z,'y!s\/5z!s\3lQ=OQ1j!s\&m!v`'jO2S=n!s_,1n!s_3o!ts$!+YM%=p!te'H!ts0I!s\3q!$$K2!#aJ3!$?G;3Q4U!%GS$!$>Q'!$?$7K!sI/S=r!sX0!s2-!$\AD!$2wV!$,1-7vQ9eO3S=!%Bl'!$3y^!t$&!#lJ-!2I|&O3S=t!t239YO8S=uO8S=v!#N#Y;FQ4\!$1h[!$1;<6O6S=w!t#-;K!$/IW!$/7:!zq%cf1!$qF$=xO2S=y!zV+f2O2S=!-s>%S=!-lD%!#?K'f3O2S=|!$W~$wQ=|!$-s'!s{$3!#w]%!{?/!~T-!$'Q4!$'?1!$'=/Q1nf2p+04Ap+04U!$VZ&i2R8__sat22!#O'$Ri2S!s8'6!s8$Si2T!s8'7!s8$Ti2U!s8'!sn%Ui2V!s8'!#C|$Vi2W!s8&3!#i?$Wi2X!s8'!#u/$Xi2Y!s8'!#p5$Yi2Z!s8'!w^%Zi2[!s8'!wj%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_5cstr!t[%_i2`4cst!$,J$`Q:TQ1j!$Gh$=}Q!$VJ'1j!$VJ/!sI+~!$VJ$!s6'>0!$VJ,>1Q:[!sA,2Q!$V:->0!#8U$>0!$V:0>3Q:_!s[,4Q!$V&-!s[%x!s[$!$V&->5Q:c!s[,6!$UP+=~!$U}->7Q:f!sN,8!sN,>0Q1j!sN,9!s_$!s=%uQ:TQ6V!sZ&:!v2,6V!v20!sI+;!v2%!s6+<!v2/=Q:[!sA,>!v21<!v2&<!v22?Q:_!s[,@!v21<!v2&<!v22AQ:c!s[,B!ub-;!v20CQ:f!sN,D!sN-<Q6V!sN,E!s_$!s=$1uQ:UQ:ZQ:\Q:^Q:`Q:bQ:dQ:eQ:gQ!$YV0!v\$H!t+&F!v\-H!v\1!sI'G!v\&!s6'H!v\/I!v\$!sA'J!v\1H!v\&H!v\2K!v\$!s['L!v\1H!v\&H!v\2M!v\$!s['N!v4-G!v\0O!v\$!sN'P!sN-HQ6H!sN,Q!s_$!s=$!v2&B!sZ&R!v2-B!v21!sI'S!v2&!s6'T!v2/U!v2$!sA'V!v21T!v2&T!v22W!v2$!s['X!v21T!v2&T!v22Y!v2$!s['Z!ub-S!v20[!v2$!sN'\!sN-TQ6B!sN,]!s_$!s=$!v2&4!sZ&^!v2-4!v21!sI'_!v2&!s6'`!v2/a!v2$!sA'b!v21!#EW%>`!v22c!v2$!s['d!v21`!v2&`!v22e!v2$!s['f!ub-_!v20g!v2$!sN'h!sN-`Q64!sN,i!s_$!s=$!v2%5!$eO%>j!v2,5y!$fX0!sI'k!$fX%!s6'l!v2/mQ:[!sA,n!v21!#K\%>l!v22oQ:_!s[,p!v21l!v2&l!v22qQ:c!s[,r!ub-k!v20sQ:f!sN,t!sN-lQ5!sN-!s_%!s=$1uQ:kQ:lf=Q:jO1S>v!#?'+8O2S>wQ1{f!$g%$O2S>xfE!sO&y!sO,@O2S>zQ1{f@!sO+{fM!sO&|!sO,!#3X$f!#3W&S>}fU!sL&~!sL,P!sL%P!sL'?0f]!sL%?1!sL,X!sL%X!sL+2fe!sL&3!sL,!zZ%f!zY'S?4!#_#'!$h3M53O2S?5!s:'!$fe&7hO3Q!$f7$!$c9$?6!sf&?6!#nJ+O3S?7!#J<'!$`w[;0Q;GO7S?!$};C!#nk:!$^oI=sQ7XQ!$^H-?9!tAC!$Z]D!$XKD!$WvD!#p}[;IQ;D!#gWK!%<209FO2!$zf$!$0D'S?:!$R2+S?;!$R9~!$R9-;Nf6O2S?<Q!$Qq'1cf5!#JA$?=Q!$Qg+!$Qd&^!#Io&;T!%}H'xQ;V!0>+%xQ7}!s1&{Q1U!sS%wf=Q1xf8!08j%!|W$cf7!#\^+!t1%!s+;S?>!s;2!$OCR!#sa$3^O2S??Q1{fc!#5$$?@fc!$OX9df2fip+03]p+04Cp+04Dp+04bp+04cO?S?A!wU$!#g_%!s+$Ki2a2H!#I_$ai2b3H1!#I9$bi2c3H1!s@%ci2d3H2!s@%di2e3H!#L?%ei2f3H!#KJ%fi2g2r!s?%gi2h2q!s2%hi2i3H!#K9%ii2j3H!#KX%ji2k3H!#Kw%k!sk'l3H!ts&li2m2r!y\%mi2n2q!s2%ni2o3H!#M5%oi2p3H!#MT%pi2q3H!#Ms%q!tr'r3H!zJ&ri2s2r!tY%si2t2q!s2%ti2u3H!zu&ui2v3H2!tr%vi2w3H2!tr%w!s+$di2x3H1!tr%xi2y2r!sR%yi2z2q!s2%zi2{3H1!tr%{i2|3H1!tr%|i2}3H1!tr%}!s+$ci2~3H1!tr%~i302r!t?$30i312q!s2%1i323H1!tr$32i333H1!t:$33i343H1!sM%!sk%bi352H!tq$35i362!#NZ$36i372q!s2%7i382H!tp$38i392H!to$39i3:2H!tn$3!y>%ai3;2H!t$$3;!s8$L!s+$M!s+$N!s+$O!s+$!$UI04!#>M+!$K7$=6Q90O2S?B!0Bg'xQ1cQ?B!|j,O2eg039eS?CQ=6Q=8O2eQ2Tp-0g03:jS?D!#gp%=9O3S?Eg03;GS?F!#h<,g03<KS?G!sO0HO4Q!sy%?HO2!%h#,101eQ=:eQ<4Q=<Q=F!s/$QQ1xQ;a!#h,$?I!#s{a!%R],;q!#s5I?J!t=&9]Q;v!#3R37S?K!$0@/GO3S?!w_%!#v$h!$/|J!$SW$!#8j,M!uXKN!tj&<!#fI$cf1!$Sk$!w;%O!uj7P!$/o/!uj$Q!uj/!z388|O2S?R!$B[$!z3+R!t;/SO2e!y6&9?!z1+Q!z+,;O3S?TQ!z#0Q!yz,!sE$U!yz,U!yz6<!yz%>Q=E!#o<+6NO2S?VQ1xQ6T!t[&W!$1t2!$1C,!$0bf!$/cQ!%9^&S?X!$/cPS?Y!u:-`Q!$/A+cQ<c!%7S$?Z!#<>3!$/B1S?[!$/E4jp+03k!$/Eo!$-TK?!{V0!{SK\!{S'f!z?&<g!%:w$?]!#?;0!{T-^!$-D0KO3!{RD9<O2S?!$dg%!{R+_!%:'$!#6_%!{O'=!{O7=O3S?`!{O<!sE$a!{O,a!{O6>!{O%@Q=D!{O-PO2S?!xp%cQ6O!#we,?cQ=KQ=LQ=MQ=NQ=PQ=SQ=TQ=UQ=WQ=ZQ=]Q=^Q=_Q=`Q=aQ=bQ=cQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ=lQ=mQ=oQ=pQ=q!z?,!#neL2!#ne$2!#ne0!s2'!#n1|;5!#lo2=uO8S?d!#l+]@!#ki3!$:[V;vQ!#k&-=zf3O2S?e!z<+f2!#jq8!~&2!#:P'Q6Of=!#jN$!}z/R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!#b9M>:Q>=Q>>Q>?Q>@Q>AQ>BQ>CQ>DQ!#c51>FQ>IQ>JQ>KQ>LQ>MQ>NQ>OQ>PQ!#`%1>RQ>UQ>VQ>WQ>XQ>YQ>ZQ>[Q>\Q!#]G1>^Q>aQ>bQ>cQ>dQ>eQ>fQ>gQ>hQ!#Ze1>jQ>mQ>nQ>oQ>pQ>qQ>rQ>sQ>tQ!#X'1=}Q>1Q>2Q>3Q>4Q>5Q>6Q>7Q>8Q!#hc2kQ:lQ>vQ>xQ>yQ>{Q>|Q>}Q>~Q?0Q?1Q?2Q?3Q!#V?C!#UBO!#T{D!%3L,!#Pw~!#Pw,?<Q;SQ!#O+`Q!#N-6!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!0s:$g!s+$!0nQ$i!s+$j!s+$k!sJ-l!s+$m!s+$n!s+$o!s+$!0nr$q!sz-!#q@$s!s+$!/Wf$u!s+$v!s+$!#LD%!s+$x!s+$y!s+$z!s+${!s+$|!s+$!#Kt%!s+$~pB21!#Oa$!#O$$!#O;$!#ON$!#KL&!s2$!~=$!#sC$!#s7$3!#K:$!#Kd$!#K$%p!#JzgBO2S?f!#Jz1f!#Jz/!#;A&G!#;A6?O3S?g!#;A;!sE$h!#;A+h!#;A5@!#;A$C!$@,%1wQ=nQ?IO2S?i!u%'i!$yP$?jQ!&in%3<hS?k!tC+!&+}%Q!#F]$lO!/Df&!#@dW!$lUg!%pK+?mQ?M!$l'E?nQ1uQ!$km$=yQ?O!#@o0S?o!$kP+!%s'1Q<4Q?jQ?!%L<%Q!$iG_9eQ4=Q:A!#<G&!$fk:?j!$i<1?pg03=hS?q!w^,!%n?$!#Opj?m!#DiJr!#Op+=y!#DV6sQ!#O`~!#O`;!#a_$9fQ4ZO3S?t!#G>Wu!#Ok1Q=xQ2:!#_P2!uc-vQ!#OY0!y=&5<g03?7S?w!&'P'5!#}t%!%ma&2:O2S?x!/M{+?wQ3DQ1xg03?Q!s]+!sU'5CQ50Q2:!%Xx%!sd%y!/QJe4=Q4Z!zPDx!zP'S?z!/XX'?{Q1=!#3O&j!&zR$f0O2S?!$<+%?|Q1cQ1jQ9vO2S?!$RW$?~p+051f1g03@3!se31O2S@0O2S@1Q1{Q@0Q?}O2S@!$HG%!s<+!s~%!0uq$O2S@3g03@ZQ@1Q@2!sL31uf!$;h$2Q2:O1S@4O2S@5O2g03ACS@6Q@1O1Q5!&xS'{!sY/!s4$Q1uQ@6Q7<O1i3<1ypB013<!sH&@0Q@0!w_&@0O2Q?}Q@5g03AaQ!#=h41c!t+0!s19c!sS&!s{$g03BG!s7%g03BjQ1c!&x~$O4O!$qf$@!s+$A!uc$j!/o-&jO2S@7Q9vQ@4g03C!$K'%!s%&3D!z,$!tM85@!/gl&Df0O1!t3&2!z@&?yO<OBO<O6f0O4S@8Q@3Q!$F+4!+S+$2S@9O!1&8$yQ3DQ@!/'%$!#Msu!uN'!{v3W!$SLZ!#7q?fQ!%mlL4YQ5EQ?!$;X&O7S@:!#;O_!%6a%!tLO!%6P,S@;!#F7H!yC'!}X$9hf!%{S$f1Q1cQ9h!#42$@<!}6%!~f&!$aw$Q1{f2Q4LO2!#645;f0!~J&BO2S@>p,1Sf@!#VL/!#N8wi3=3Hx!#DT$=O2i3>2Hx!}~$>!{E%O8!$Vx2!#`%%1iO2S@?O2Q?S!#45$!#Ae&Q!#A`-PQ@?O1g03D3Q1QQ9>!%}k%S@@!#Aw%!#C|%!#CY/=AO4!#D+4BO3S@A!#D+;!sE$B!#D+'@B!#D+5Ce!$YF,O4g03DSS@C!sw/!$Vy$!sz$O2S@DQ=9Q7>Q@DQ=;!s/'=!s/'?!s/'BQ3uQ@D!%`4-S@EO4S@FeS@GQ@FQ8UQ5NQ5NQ<BQ1uO2S@HQ5@O2S@IQ@IQ5NQ!s7$p-0f0!sM+p-0f1g03E\S@J!&Pg%5QQ1=Q5@!%87+!$VM$d!$VM,f1O2f0O2O1f2O4O2i3?1si3@1kn200113<00012113?13@i3A1a!s?&A!s?'<12A!xy$AS@KQ5Q!tm%Q5Q!th%!$WC$O4!%9M+S@L!v,$I!sS68|Q1iO4!&M]$@M!sN&!sW+!s8+!t56<Q6MO4Q54O4S@N!sN=B!t]4O!s{@Q!s{+P!u,?57!sN+Q!xS$IO1S@RO3S@SO3S@TO3S@UO3S@VO3S@WO3S@XO3S@Yg03FaS@Z!w}&1cQ1d!$D~$mO2S@[!%KE$@\!s@$QQ1dQ1QQ3!&Pe,S@]!sR&^Q@[O2!s@/_Q1o!#AG'3D!um+1S@`g03GlS@a!#<m&!t5$b!#H|f!#AR$!&5uEx!&5r3!&AO2@cQ:T!v,-d!%tK,mQ1yO3S@eO1S@f!s<%!sQ%!$4r$m!v,%9u!sf-g!$4h,@hQ:[!sB-iQ=Y!#4o+@g!#Bh$@g!sE$!$44'@jQ:_!s\-kQ1{!tZ&2S@l!sg$!s7$!sg%x!sg$!$4u-@mQ:c!sg-nQ@!uI'@[!$4v-@oQ:f!sO-p!sO-gp,1S!sP,q!sa$u!t:$u!$H:&!s[$rQ!v9'!$H:,mQ1n!$H/+!sN$s!v7/t!$H/&!sA$u!v61s!v6&s!v62v!$H/&!s[$wQ!v&0!-L]%@s!v&2x!$H/&!s[$y!uX,1n!v%0z!$H/&!sN${!v$-s!$H/-@|!s_$!s=%!v#$!|'+}!v#,@]!y9-^!v#%!sN+~!v#-A0Q:[!sA+A1!v#1~!v#&~!v#1A2Q:_!s[,3!v#1~!v#&~!v#1A4Q:c!s[,5!uW-^!v#/A6Q:f!sN,7!sN-~Q@]!sN,8!s_$!s=$!%z&+Q!%y}%!t}$Q=YeSA9O1SA:Q!%y}-!sD$SA;f=Q!sE%<Q1wQ!$;H'!sE&=fE!sE&>!sE$!$;>&!sE&?!#b=A!s%/!%$d2!%v,'o!$9t0GO2SA@!$9t2?5O3!%v8$AA!#<B$!$9{$AB!t#4!%v}&!$:a+h!$:j3i!st&!sq0C!sq&!s/,B!s/4!sJ~!$<3-!s$?SAD!#o~E:!s624Q7kO4!'%45!sO36!'$`%:O2O4SAEO!'%F<!sa35!sa&9!sa%F!'%b37mf:!#q_,!s2-O4O4SAG!#KRZ!$]N8<O6!#IrA!%t:$7O2SAHQ5EQ!$_}'SAIO7SAJ!#ihB!#`X:!%xDU=t!%xD2AK!#ZzH!%tS%rQ5F!''M/X!s}'oO3QAH!&UZ,SAL!#tVY!#b`E!vt%75O2SAM!#NBGAM!wC0O7SAN!w@Z!vRK!$fq%qQ9e!vR84YO3QAMO3SAO!vU-P!vU~!vU$3=O2SAQ!zE+R!{C;=O6SAS!$flD!vFb7q!v;79O3QAQ!yg0T!tWC!'0>D!'-LD!',1D!'+\-!%9EVJ!$l~+4Y!%s1$AU!#VGH!s[$AU!}<%!sl+;J!&#10o!v\%5FO3!v^,7SAV!%sB-SAWO!%sMjH!s+$Ii3B4__x9pB013Bi3C5__x10!s5$!s[%!$HcC!s%/wf:Q1{f9!#>J'XQ@eQ!%su'AY!#Ci&QQ7}!&UD-!#Br%f4O2SAZf;!#Bh-[!#BW'f:!#Xu$:!#A:%\O2SA]Q!s},cf9Q1i!sw/5O2SA^f<O2SA_!$J:+!sw';O2SA`f?O2!sl+f;!sd,6O2SAaf=!t],!'0d+;!'/;$Abf!$d]%1cf<!&GR$;O2O!%u-0;f:O2SAcf:O2f=!sV+=!1cQ$Ac!sW4<!ti%df;!sW2!tC%eQAd!sZ%{Q1U!tP%!uJ%cf:!#PF$AfQ!%th$!sy$;]!w51Af!t7+!vs$!sB'!s$%!ub%!s+ASAg!sG>!#|ZH!'1R%pB113!sJ$3!sJ%!$Lx,{fC!x\&hQ;Nf5f<fC!$Lq96f=fDf4f;f3fBf2fIp!/e}&>p!/ZQ%4COFSAi!#Pw,!#}p9!#{`~!#{`A:Q!#ZhC_!%27-Aj!&fv8O2SAkeQ!s&&SAlQ8UQ@IQ@KQ@MQ@XQ!#Vx&p!&s<'Q50Q9vg03IGSAm!#Uu%9vO!#z_&?!$#:$>!#znG!#6h9!&kDB!#t4$!#eQ'SAn!%t~I9iQ1xQ@<Q4JO2SAo!{,$!%kw9O:SAp!w-?Aj!$Dc$Aq!&a\-O2SAreQ!s&&SAs!vq-LQ@WQ!w'3VQ!sJ0NQ@U!w=+!2E=%!&Nu%:Qg03JaSAt!w=&:QO2SAu!#Z4l!&?e'!#Z4Gb!#Z/3Av!$El2!#mMl!1o@A7W!#l&/O7SAw!#=h_!%P%'4YO3SAxQ!$Fe-!#=hF:BQ;1O3SAy!#=k+Ax!su&z!tv+!$GSOA{!#<Q,!1o&&U!&Yp$SA!$gk&<aQ!$Dj%MO2SA}!#81'A}!$[k$A~!sG$af2O2SB0O!#mf7!#6e$SB1!-lX'1UO2SB2!$H3/nO4SB3!|G1!|DB9<O2SB4!&'>-O2SB5eQ!s&'!{u,OQ@T!{u,@\Q@_Q6P!#c<'@`Q@aQ@bQ@cQ@dQ@hQ@iQ@jQ@kQ@mQ@nQ@oQ@pQ!#^A4!%<^&B6!#[@+!&Vy+mQ6O!&Vn+!sN$7!#?V,B8Q!&Vi%!sA$9!#[@/B7!#<b$B7!#[@0B:Q!&VY%!s[$;!#[@/!s[%x!s[$!#[@-B<Q!&VI%!s[$=!#Zp+6O!#[@-B>Q!&VD%!sN$?!sN,B7!&VD-B@!s_$!s=$1uQ@}QA0QA1QA2QA3QA4QA5QA6QA7Q!#[j0QA:QA;QA<QA=QA>Q!#Z`O!#Vv,!#TXD!#SAD!#Q9D!#Ok~!#Ok0:@!#Ok$!#OR-B!$ki+!#H\t!#HT$!#HKYAXQA[Q!#G5357O2Q!#Fy,!#C<~!#C<$Q!#B>~!#B>~!#4p&B!#B'8BBeQ!s&'!#4r+PQ@S!#=i4R!#=i$QAtQAuQ!#<$f!#;7a!#;%$!#:Z%!&m^'QO2O3SBC!#;?MBC!#;?$BDQ4=Q!#;1ZBE!v&,!#:x5QO2SBF!#:x'BF!#:x$BGQ!#:nBHQ!#:NKB4!&'M-O2SBIeQ!s&'!xO,QQ@R!#GQ3!&&u$:QQAm!xO/Q!#G8W!&=5B!#V1%b!w?$!#GC/!#G@I;e!#Ol&d!vg$!&=4CO:SBJ!vW<Aq!&$T-O2SBKeQ!s&';y!vW%!&$64g03L;SBL!s{&AjQ!#}{'@YO3SBMO3SBNeSBOQBNQ4FQ3w!#|<$BPQBMO2SBQQ1IQBPg03MASBRQ20g03NHQ<|Q3u!$%J%<B!ti$7>Q<B!'E'%!#{?%BSQ3uQ<!/yv$!'K&$7`!s/&!%xi;1!s541Q2FO!%vg?Q!'Kx,Q3ug03OKO1O5SBTQ2!'J[0<sO1SBUO1SB!/N>$1SBWQ4GQ7>Q2TQ93!s/<4GQ3uQ2T!%{E,BX!uD$?!uZ$Q8L!ux$!'6?'BY!sD595O2SBZ!s?6DO2SB[!s?/!sf8AO2SB\!sM23u!s4'O1SB]!tn,^!s,%_g03PPSB`Q2IQ<DQ<}!$:f%8ZO2Q@EO5SBaO7SBbQ!y'%cdQBcg03Q\SBdp,2fxQ20QBTQBWQBXQB_!sl&@Ep+05aQ8ZQ8[!#S#$Q2!-?%%5^Q2Kg03RgSBeQ8}Q7`O1SBf!y@-l!yN+BS!s/&9<!sF,4~O1SBg!s7,50O1SBh!s7-!ug$i!s7-2O1SBj!s7-3O1SBk!s7&<?!s@-GO1SBl!tF'5!s@'!'JM%!sN+8g!s40h!s40i!s40j!s40k!s40!ub,9C!s='~!sF-o!sT0p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!s40x!s40!uv1z!|o%!}~%!s$KSBm!s?;nQ7>g03T0SBog03U6SBp!'RM/!+<4&1!&,H$BoO1O3SBqQBU!te$wQ!%gS'!%gB'!%g1'<{!s/&!%g:'2l!#3t%<G!|/%r!&-_%!sJ/!#Lq%!sB8p!s=84~!s=850!s=9!t&952!s=93!s=94!s=9G!s=88e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9!w{98q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=%!%oJ+!s$[SBs!s1,tQ7>Q=7Q=8!s/&9?!s/'=!s/'G!sJ'AQ3uQ=7!}Z%u!sk,vQ!$BX'=7O2SB!u-$!s4$Q!'Zr$!uE$!s=0=!s=%3uQBw!%?o%BxQBu!sq&@IQ<BO2SByQ5Q!s4%Q@Q!'Z?,B!~d$!sE0P!'Zx$B{!s@4O!s_/|!sE4NQ9DO4SB}!s@4MQ95!u3&!s=/L!sv,!u8$y!v1%~!v1+C0O3O9SC1Q<2!#Bs%4FQ5Ng03V<SC2Q3w!&B8$2SC3Q5QQ!s9,Q!s[$O4SC4O2Q1IQC3g03WESC5!#=0+4G!#=3%BaQ!&C'&8QC4O3dQ4Hg03XFSC6Q16f0O1Q16f1O!%Et$IQ16f2O1f1f0!&M2'6`!+ND%!s/$!'Pu$C7!#R4%!sI+!+O/$!s/$0O!'m`&6f3O1!sA$!#Xy&C8QC7!sB&4O1!t$$!sB&g03Xd!57S%3!+OC93D2b2pB013Di3E2b1!s2$EpB012ASC9Q!uM4C8pB113D!s+$EpB1!sO$:f0Q1<Q2JQ1PQ2IO1SC;!$\[&I!vw%!uM$!sK%!uO$Q1<QC;O2O3d!$[Z%ESC<f6f5f4f3f2Q79QBPQBM!s+$!#H;&!#mM$b!#mM-C=f0O3i3F1l!u4$FSC>f1QBbf0O6ON!'t-+1wg03YHSC?QC=g03ZMSC@QC1O1SCA!wg%wQ16Q15O1SCBQ!$iJ&[QSCCf0g03\XSCDg03]`Q<Dg03^hO2SCEQCAO2O2Q9!zK$F!ud$=Q1J!+T`%CG!&GL%d!x\'H!#O^,L!tf%_kSCI!$Mu%_QC=QC1O4!'u}:!-%>%5!-%>$SCJ!+>M'0!&F&%!uW$`oSCK!uW&LO2O1g03b1SCMQC=!se$g03c8SCN!sJ&OO!,:t$O4O!'tA+1!+e~-1wQC?!wK&c!wK0PQ!vb,CBQ!u|+!us+e!us'Q!us2Q!un+`QCP!un@!/ek%5!/ek$SCR!un5PQ!ua%QCMQCP!s|&!uO9!'z8Oe!tI&b!tI&SQ7b!+]RXc!'z8'a!'z8+!/]D&!+A6:dO!+A63!'yo7e!'yo9e!+]'ISCTf0!xX3e!xX0U!xXCg!{\%VO3SCW!x[<bQCU!x[5CS!xA5U!xA/U!sb&!xA3!u#0f!u#0XQCAf1!u#51J!#6~$SCY!u0&h!zb'Z!u,<cQCX!zb@!,{O%5!,{O$SC[!+Hy-!uG%X!uG/!|Z&!uG2!zZPi!tA&f!tA&\!zZ\g!zZ+e!zZ,e!zZBh!zZJi!zZ:i!zZL]f0!xS,h!xS0^QCAf3!xS86!xS%_!t=&k!s5%`O3SCa!xV<f!t4&i!t40b!zp6\!xO+4!xO'b!xO/b!su%!xO3!tv57!tg%c!tv&l!zK'd!ts<g!ts&j!ts0e!z^@!,sn%5!,sn$SCf!u5+!&YV&Ce!u5/e!sS%!u50!z\Pm!t?&j!t?&g!z\\k!z\+i!z\,i!z\Bl!z\Jm!z\:m!z\Lhf0!xA39!xA%i!sr&n!xA'j!xA<j!xA&m!xA0k!z66g!x#+!&]`&Ck!x#/k!su%!x#1!t9/!$0S&n!t90l!yT@!,l,%5!,l,$SCm!tS+9!tS'l!tS/l!sS%!tS-!yRO6!/YT%5!/YT$SCn!yR\o!yR+m!yR,m!yRA60!yRI6!/X{96!/X{JSCof0!w_,!&EC%60!w_0p!xr6n!wE+<Q!&dK,61!s`0q!wX/q!vn%!wX0!wC9!,dL%5!,dL$SCr!t;+=Q1P!#bU$Csg03d;SCt!sP%1s!+7Y%!+qh+CuO3SCv!t;&SCw!$|>+!uA/!t+2!uA+2!uA0xQBfO2O1SCy!uD$!zS$oQBq!uDD!1JX%6!+^#%Cz!t>+>QCsQ!u7$60Q1sQ!u#%{!sv&!}`%ef0O1QCwQC9Q!#L\&7aQCs!#LT%7`!#LT17a!#LT+s!#LT1|!#3#&K!sP$`Q!5Vv%<!sm$dO3QCsO3SC}Q79Q1=QCs!yl$!uN9!/W6%6!/W6$SC~!uN+@f0!uM&2!uM'!uJ+012Ff1Q7af0O6!t%;4!t%&1!t%%D0!t%+?!us$!t&$1!vQ+D1!wI'8HQ8IQCuQ8I!t&;!,_-%6!,_-&!t#&A!t#,3Q1sf0!u&03FSD2f0!yy'!}}&6!#n,$D3O2SD4g03e=SD5!zC-QD3!'{b:9u!sK+9w!$/s$7!xZ%9wO2SD6O!'&U&D7!$>E&u!tH$!$DW%!sO%O2SD8!t\,fNO6O4!vw2!w`/!u\,!wa$D4O3SD9!|1'D:g03fZSD;!wL$!v'$!sR%!ui+!5Yb$D<!+4P$61Q@7O7!#5kR64!w1-!vs&D<O2SD=O3SD>!#6/$62!s;$O<g03h<SD?!t2C!/y}'!3\N5!%'e$63O1!tN%1j!x;3!+<>$D@O2SDA!uR%!$BR%rQ?s!%`w/`O!#{i/SDBQ79Q5@Q50Q5@!$Jb&j!%,_'SDC!%6J%012ASDD!t$'uQ?v!%_5/!t$2Q1xQ?}!%TQ$DEeQ3EQ1@QDAO2SDFg03iUSDG!v\$!u,$HO6SDI!tZ/g03jeSDJg03knSDK!waA!vC&4O1O8!u6-!zH%Ag03m@SDLQ!1s1'3^Q4iO4SDMQ7>Q5O!s@+p,!2hz%SDN!sA2!2[r0SDO!sF4!2ON-SDP!sF4!2Cf-SDQ!sF4!28b-SDR!sF4!+FT'kO4SDS!sF3!2+6,!+V72!y:%O2!#aH&5OO1SDT!#eM/DUO3Q1j!$I<$nOSD!'87$3eQDU!s>%!$$xG9g!$$#D9i!$#g<!4:X$S!%5f$DWeQDWeSDX!tJHAn!tJEAo!tJ@Q?}Q30O2e!s2&!'Bn%3eO2O2eSDYO7O5QDJQ!zQJ3O1O8SDZ!v`%O3eQDFQDHO6fVOE!31/C!#3t%4Q1sQDAO3SD[O8SD\g03o]SD]!#DFL!,f'%6!,f'%!#DCY68!#DC&66!#4/+6!#DCA9!#DCI!,eO96!,eOHfCQD]!u~D!/cX%6!/cX$SD^!#9Y'DQ!+w{+D_!v=Y7!v=+5!v=,5!v='SD`!v@:8O3SDa!vC,!#L}'DQ!5cr+Db!sA3RO2SDcQ8!/G{%!sA/YO2SDd!v_&!/cu$SDe!vz+!sK%[O2SDf!sK,!s6$g!w/;!zK&5!#F1,!uY'4!#9y$hO2SDiO3SDjQ<!#E-;8!wI&5!w2&k!wI+CQ7aQDj!#AK&!wGV6QDj!wH&4Q!t^%lO<SDm!ss$!||CDjO8SDn!we-QDj!xF$O3SDo!s>$!08L8QDjO5SDp!wM0C!'2b$Dq!x-&r!sD3!x-$s!x-$SDt!sD3!wy$u!wd&8!s6&vO3SD!sN1!w|$x!sN,!s6$yO3SDzO2SD{O2SD|O2SD}O2SD~O2SE0O2SE1O2f2Q<4QDmQE1f1!s1$nQE0f0!s1$oQD~Q<4!,F+$QD!00Y&6^O2SE2!,F5167!-ih%SE3!,Lg,!s]-bO2SE4!s]6d!s]%5O5SE6!s`7eO2SE7!s`6g!s`%8O5SE9!s`7hO2SE:!s`6j!s`%;O5SE<!s`7kO2SE=!s`6!$hm$E>O5SE?!s`7nO2SE@!s`6p!s`%AO5SEB!s`7rO2SEC!s`6t!s`%DO5SEE!s`7uO2SEF!s`6!#H8$EGO5SEH!s`7xO2SEI!s`6z!s`%JO5SEK!s`7{O2SEL!s`6!%PF$EMO5SEN!s`7!zA$O!s`5!,S=$SEPO5SEQ!s`67!sE$R!s`6!+r{$ESO5SET!s]46O2SEU!s]68!s]%VO5SEWO2SEXO2SEYO2SEZO2SE[O2SE\O2SE]O2SE!{`$_O2SE`O2SEaO2g0407SEb!#W-$65Q!|#%E3Q1jQDip+01G!$I82!%}$~!%}$C!$I>2^O2O3SEc!$db&Ed!%rFZ!%};5!vN$eO2!$P:?!',W4!&95$EO5SEf!#B}0N!%};~!%};&!vA%Ec!$Kt$EgQ!%]1UEh!%]1&!%}I&!$Kf%^O2!$Go$!%]99Ei!%}N0eO3SEj!#E{21cQE2!$ff$Ek!#M|$Ele!#O];a!#O]1Em!#N%+!#O:=!s]2Q!#O/,iO2SEnQ!#O&%hO2SEoO6SEp!#P^0tQ1xQEk!#IC$EqQ1xQDCQE!#?;+ASEr!#IQ+!s%%:4!%3V2U!+Hw33Q=rO4SEsO4SEt!xhC!+C\D!+C/a!y;%!$}}'9!w|$u!$RzMEu!%d7$EvQ4=Q!}E+O7SEw!$[nP!vf,!$xc-0f2O2SExf2!+B/$Q!+_4$Ex!#5W$y!$x\%3O2SEz!s`,Ee!zk%!&i-$!xc${!$Sb'E{!%VR$E|QEeO2!~EBBf0p!+@j13A!~K$O5SE}!{H1tQ!yC%?}!yC&SE~eQEnQEoO6O=Q<4QE6QEaQ!#6x-4Q54QE5!#6x+C!#6x~!#6xcbO2O3SF0!#6x&F1!#6xmbO2SF!wYC7Q!#6^~!#6^AF0!#6^$F3!#6^VF4!#6^9b!#6^AF5Q!#6M84!#6M$F6!#6M$F7eQEmQ!#5#7F6!#5#$F8!#5#&4!#5#,F9!#5#=!#4Z~!#4ZI!w7%!#4LI!#4>$!zc+O7SF:!#4>ZEyQ!#3b-F!wo&!#3X&E|QF2!#3MDQ!#324!wN%?}!wN&SF;!#3229QE`!#32/7Q54QE8!#32$f~!#3/~!#3/ce!#3/$!%$e'F=!#3/meO2SF>!#3/~!#3/c<!#3/%!&A2WF@!#3/9e!#3/BA!#3/97!#3/%B!#3/%C!#3/=B!#3/%D!#3/&7!#3/-E!#3/~!#3/e?!#3/T!%nu,FF!#3/j>!#3/4>!#3/XD!#3/&!,EQ$FG!#3/2<QE_!#3//:Q54QE;!#3/%z!#3/~!#3/ch!#3/$H!#3/'I!#3/mhO2SFJ!#3/~!#3/cH!#3/%K!#3/WL!#3/9h!#3/BM!#3/9:!#3/%N!#3/%O!#3/=N!#3/%P!#3/&:!#3/-Q!#3/~!#3/eK!#3/TH!#3/,R!#3/jJ!#3/4J!#3/XP!#3/&!3}U$FS!#3/2?QE^!#3//=Q54QE>!#3/%v!#3/~!#3/ck!#3/$!,r2&SFU!#3/mkO2SFV!#3/~!#3/cT!#3/%W!#3/WX!#3/9k!#3/BY!#3/9=!#3/%Z!#3/%[!#3/=Z!#3/%\!#3/&=!#3/-]!#3/~!#3/eW!#3/TT!#3/,^!#3/jV!#3/4V!#3/X\!#3/&!wN$SF_!#3/2BQE]!#3//@Q54QEA!#3/%r!#3/~!#3/cn!#3/$`!#3/'a!#3/mnO2SFb!#3/~!#3/c`!#3/%c!#3/Wd!#3/9n!#3/Be!#3/9@!#3/%f!#3/%g!#3/=f!#3/%h!#3/&@!#3/-i!#3/~!#3/ec!#3/T`!#3/,j!#3/jb!#3/4b!#3/Xh!#3/&!wN$SFk!#3/2EQE\!#3//CQ54QED!#3/%n!#3/~!#3/cr!#3/$l!#3/'m!#3/mrO2SFn!#3/~!#3/cl!#3/%o!#3/Wp!#3/9r!#3/Bq!#3/9C!#3/%r!#3/%s!#3/=r!#3/%t!#3/&C!#3/-u!#3/~!#3/eo!#3/Tl!#3/,v!#3/jn!#3/4n!#3/Xt!#3/&!wN$SFw!#3/2HQE[!#3//FQ54QEG!#3/%j!#3/~!#3/cu!#3/$x!#3/'y!#3/muO2SFz!#3/~!#3/cx!#3/%{!#3/W|!#3/9u!#3/B}!#3/9F!#3/%~!#3/$G0!#3/=~!#3/$G1!#3/&F!#3/,G2!#3/~!#3/e{!#3/Tx!#3/+G3!#3/jz!#3/4z!#3/W!wN%?}!wN&SG4!#3/2KQEZ!#3//IQ54QEJ!#3/%f!#3/~!#3/cxO2O3SG!'#}&SG6!#3/mxO2SG7!#3/~!#3/bG5!#3/$G8!#3/VG9!#3/9x!#3/AG:!#3/9I!#3/$G;!#3/%<!#3/<G;!#3/%=!#3/&I!#3/->!#3/~!#3/d!w7%!#3/O!zc+O7SG?!#3/iG7!#3/3G7!#3/X=!#3/&!wN$SG@!#3/2NQEY!#3//LQ54QEM!#3/%b!#3/~!#3/c{!#3/$!&ve&SGB!#3/m{O2SGC!#3/~!#3/cA!#3/%D!#3/WE!#3/9{!#3/BF!#3/9L!#3/%G!#3/%H!#3/=G!#3/%I!#3/&L!#3/-J!#3/~!#3/eD!#3/TA!#3/,K!#3/jC!#3/4C!#3/XI!#3/&!wN$SGL!#3/2QQEX!#3//OQ54QEP!#3/%^!#3/~!#3/c~!#3/$!&I9&SGN!#3/m~O2SGO!#3/~!#3/cM!#3/%P!#3/WQ!#3/9~!#3/BR!#3/9O!#3/%S!#3/%T!#3/=!$l=%GU!#3/&O!#3/-V!#3/~!#3/eP!#3/TM!#3/,W!#3/jO!#3/4O!#3/XU!#3/&!sf$SGX!#3/2TQEW!#3//RQ54QES!#3/%Z!#3/~!#3/b72!#3/$!&7Z&SGZ!#3/l7!vN$[!#3/~!#3/cY!#3/%\!#3/W]!#3/872!#3/B^!#3/9R!#3/%_!#3/%`!#3/=_!#3/%a!#3/&R!#3/-b!#3/~!#3/e\!#3/T!&??,Gc!#3/j[!#3/4[!#3/Xa!#3/&!wN$SGd!#3/-!~~/U!~~$V!~~&Y!~~~!~~e6!~~%e!~~+f!~~n6O2SGg!~~~!~~ee!~~&h!~~Xi!~~:6!~~Cj!~~:U!~~&!$cO%Gl!~~>!$b%%Gm!~~'U!~~/n!~~~!~~gh!~~Ue!~~-o!~~kg!~~5g!~~Ym!~~'!wN$SGp!~~-!'4;+!s$1QDoeQ<4QDpQD}!$yW/!1zS5QDj!1oA,SGq!s@1!/A\$6O5SGr!s@1!1Zm+SGs!sA1!1QR0SGt!sE1!1Hw'SGu!s@1!1@z'SGv!s@1!19['SGw!s@1!12r'SGx!s@1!1+g'SGy!s@1!1#:'SGz!s@1!0zC'SG{!s=-!0zD1SG|O2SG}O2SG~O2SH0O2SH1O2SH2O2SH3O2SH4O2SH5O2SH6O2SH7O2!#7w-!wQ'!$d|'28!#7z~!#7zb5:O2O3SH8!#7z&H9!#7zl5:O2SH:!#7z~!#7zbH8!#7z$H;!#7zVH<!#7z85:!#7zAH=!#7z85x!#7z$H>!#7z$H?!#7z<H>!#7z$H@!#7z%5x!#7z,HA!#7z~!#7zd!w7%!#7zO!zc+O7SHB!#7ziH:!#7z3H:!#7zW!wN%?}!wN&SHC!#P'1GqQH7!#32-!#7F&!#32+4!#\7~!#\7c!%aI$H!'$h&SHE!#\7m1O2SHF!#32~!#32cD!#32%G!#32WH!#\791!#32BI!#3286!%$W%HJ!#32%K!#32=J!#32%L!#32%6!%#1-HM!#32~!#32eG!#32TD!#32,N!#32jF!#324F!#32XL!#32%!wN%SHO!#322rQH6!#32/!#C8%!#32+0!#32~!#32]PO3SH!-Kc&SHQ!#3&l3?O2SHR!#3&~!#3&cP!#3&%S!#3&WT!#3&83?!#3&BU!#3&93!#3&%V!#3&%W!#3&=V!#3&%X!#3&&3!#3&-Y!#3&~!#3&eS!#3&TP!#3&,Z!#3&jR!#3&4R!#3&XX!#3&&!wN$SH[!#3&2sQH5!#3&/!#Nz&!%1A+l!#?7~!#?7c!#KC%\!#33']!#?7m:O2SH^!#33~!#33c\!#33%_!#33W`!#?79!#KCCa!#339;!#33%b!#33%c!#33=b!#33%d!#33&;!#33-e!#33~!#33e_!#33T\!#33,f!#33j^!#334^!#33Xd!#33&!wN$SHg!#332tQH4!#33/!#Zl-!#37+h!#37~!#37c=!#37$h!#37'i!#37m=O2SHj!#37~!#37ch!#37%k!#37Wl!#379=!#37Bm!#379>!#37%n!#37%o!#37=n!#37%p!#37&>!#37-q!#37~!#37ek!#37Th!#37,r!#37jj!#374j!#37Xp!#37&!wN$SHs!#372uQH3!#37/!#f^%!#32+d!#32~!#32c?!#32$!'Zh'Hu!#32m?O2SHv!#32~!#32ct!#32%w!#32Wx!#329!#KPCy!#329!$q:%Hz!#32%{!#32=z!#32%|!#32&!$q:-H}!#32~!#32ew!#32T!'^0,H~!#32jv!#324v!#32X|!#32&!$q:$I0!#322vQH!#ol/!#rP&!#32+`!#32~!#32cFO2O3SI!'GU&SI2!#32mFO2SI3!#32~!#32bI1!#32$I4!#32VI5!#329F!#32AI6!#329G!#32$I7!#32$I8!#32<I7!#32$I9!#32&G!#32,I:!#32~!#32d!w7%!#32O!zc+O7SI;!#32iI3!#323I3!#32W!wN%?}!wN&SI<!#322wQH1!#32/!#~B%!#32+\!#32~!#32cK!#32$=!#32'>!#32mKO2SI?!#32~!#32c=!#32%@!#32WA!#329K!#32BB!#329!$Y-%I!&A#$SID!#32=C!#32%E!#32&!$Y--IF!#32~!#32e@!#32T=!#32,G!#32j?!#324?!#32XE!#32&!$Y-$IH!#322xQH0!#32/!/-n&!#32'!&?G&?YQ?[!{~~!{~>!'[W$!{pTI!{p0A~!{`<J!{`:N!{`&K!{`&L!{`>K!{`&M!{`'N!{`/N!{`~!{`f!w#%!{`P!/;/-IO!{`j?Z!{`4?Z!{`YM!{`'!wN$SIP!{`3yQG~!{`0!-XG&!{`+T!#;l~!#;lS!'P`'SI!#x@m6!{G$!#x@~!#x@]B!$mPWIS!~V0BG!~V<T!~V:!$U-%IU!~V&V!~V>U!~V&W!~V'!$U--IX!~V~!~VfB!$m@T!zE+O7SIY!#;8j!#wz4I!#wzX!wN%?}!wN&SIZ!~V3zQG}!~V0!$Ej%!~V,P!~V~!~VU:?!~V+[!~VnSO2SI\!#G-~!#G-b:?!#G-%]!~dX^!#G-2?]!#F~@_!~l:T!~l&`!~l&a!~l>`!~l&b!~l'T!~l/c!#F~~!#F~e]!#>DT?!~l-d!~lk\!~l5\!~lYb!~l'!wN$SIe!~l3{QG|!~l0!$Q>%!~l,L!#S2~!#S2cX!#S2$!,#1'Ig!#3&mXO2SIh!#S2~!#S2cf!#3&%i!#3&Wj!#S29X!#S2Bk!#329Y!#32%l!#32%m!#32=l!#32%n!#32&Y!#32-o!#32~!#32ei!#S2Tf!#32,p!#32jh!#324h!#32Xn!#32&!wN$SIq!$m$9!$]&0!#3/+K!#3/~!#3/c\!#3/$r!#3/'s!#3/m\O2SIt!#3/~!#3/cr!#3/%u!#3/Wv!#3/9\!#3/Bw!#3/9]!#3/%x!#3/%y!#3/=x!#3/%z!#3/&]!#3/-{!#3/~!#3/eu!#3/Tr!#3/,|!#3/jt!#3/4t!#3/Xz!#3/&!wN$SI}!$m1Gp!$m1$rQD|Q!'0Z$!&hf'PO2!s6$IQ1=f0Q1W!&}6%FSI~!'3[$Dqf;Q2PQ4FQ2TQCCQ2PQ7>QCBQ2R!s/&1!2Y`'{O!2WU$Q3uQC!'l@%SJ!6$-%SJ1O6!tX$tQD{g041ESJ!tM$Ds!'5C/8!'5C,g041cSJ3QBnQ2R!so$1Q8Df?Q2RO1SJ4Q4FQ1=Q8DO2SJ5O6QD!/2Z$=Q8D!uQ/8D!uQ'QJ5QDcf0O6i3G1ApB213G!tf$wQDzf;Q2Y!ud-YQ!u6,6f;Q2[!sC-[!sC-7!wC7i3H2G!+/=$Hi3I2D!s2%ISJ8i3J3Hms!s6$J!s+,2Ei3K4__rc!s:$KpB013Ji3L4Hinv!s4$L!,4%$n211100001012!s/$0!'9J$Ei3M3Hfr!sS$M!sSEN2HR!sR$N!sRC!s+$1!sL'0!sL-122000i3O1e!u-$Oi3P5Hacc!uW%Pi3Q4Hac!uK%Qi3R4Hsok!s4$Ri3S3Hf!+2C$Si3T3Hv!s3%Ti3U5Hpin!sk%Ui3V4Hsc!vb%Vi3W4Hsc!+3A$Wi3X3C4!s3%Xi3Y3C4!+2}$Yi3Z2Ew!uW$Z!'`S$!+5f$!0Ou+MO3SJ9Q!0Ok2!0Nn'Mf0O6SJ:Q!/'O%!0NV1!/qW$3SJ;Q8SQ8T!/1<,1Q!/$p1!0Gb2MO1SJ<O4SJ=!sQ'2Q93Q!0GX,!sE%>Q9TO3SJ?O3SJ@O3SJAQ!06-1J@!0+J/J=QJ?Q!05H4MQ1M!05>+M!s+$!v0%M!/2\p4B!0~P/!#6I:!tL+!wO$!+K,0Q9!s?$!':4$x!s1%!tiK!+e<\!+IqIBQ5EQ!04@I=[Q1{!u6$!03{:JB!/2T1!03E8J<O!/8V?J=!/8V/!yN$Q!0331!sj$!s`5>O4eQ!/2]+Q!/2X9JAO3O4SJCeQJCQ!/2S$!/2CsJ>!s/'=Q!/1}7JDO3SJE!/1}5JEO4SJFeQJFQ!/+$$!-e#$!-dM$!,5t$!+3[$!+3H&QBRQ!'oN1!+/PAJ<O2SJGQ!+/&%JHQBaO7SJI!+-a$JJdQJJQ!+-\6JH!+-\JQBeQBfQBnQ7>QBoQ!+$V5!9~4'JK!+$^1JLQBUQBtQBvQ!'u;'ByQ!'tr'!'ta'!'tK'!'t:7J<O4Q!'sl,JMO3O9SJNQJE!'+u%4FQ!'sW3!sF$O4SJOO!'sW%Q!'sR4!vT$Q!'sR+JO!'sR$Q!'oh8C>f1QJI!'o74QC?QC=QC@QJNO1SJP!'eo,!,>b$CCf0QCDQCEQJPO!'nd'JQQ!'nD3Q!'n?0JN!'P|2!'m}6QCK!tJ&R!'Pq'!'ms$QCN!s@&S!'mnICPQ!u80JQQ!'mDB!ts5!'m&7!tk-!'m&%!tc:Q!'iv0CU!t`5!'iIA!t`5!'iI7!t`-!'iI%!t`4!tR'XQJP!'i6,JQQ!'hnB!tR5!'hT7!tR-!'hT%!tR2Q!'eH&C^QJP!'e5,JQQ!'dj?Cb!tR6!'dW7!tR-!'dW%!tR3!t@,!'d7>Ce!t@6!'cb7!t@-!'cb%!t@0Q!'`V&JQQ!'`6?Ck!t@6!'_{7!t@-!'_{%!t@1!s~/kQCl!s~6!'_N7!s~-!'_N%!s~-Q!'\B2Cp!s~6!'\/4Cq!s~/!'[t%!s~/!sf0!'ZT-!'Y<&!'[M-JKO2SJTO3SJU!'R=&JV!'[HD!'Z}0JL!tM:!'Zc<!tB%!8?+$!'Zc0JVQC|Q!'YS=!'Y9<JT!'Y9G!'Xw=!te%X!uC'!'Xw$JTQD2f0QD4Q!'W^$JK!'WY,!#E},9uQJK!#DA$!'W@,JY!'W@0M!'W;+JZ!'W;5D:QJ!#J?$!#N;/p!#N3,!#N'H!#M|H!#Mvh!tl$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!#Lu+!+/1'102!t7$!s'$!'hg8!0}v$!0}#-!0|nHQ4GO!0|oA!0|:Bei3[2E!,#j$[!zy$2eQ8>O1Q1tQ8?Q!0{b:!0{7$!0z@-!0z/A!+5g$J[Q!0yJH8GQ8OQ8Q!#H9&!#Gq&U!'mf%XQ!0u5X!sL&!0w{'!0uE1O3Q8[O3!'g2'J\O3SJ]!#Px5!/R|+!0p{2!#H=,!#HO'!#Ha'!#Hs'!#I,'!0n47dQBUO1SJ!tR$_!#CK'3SJ`O3SJaO3SJbO3SJcO3SJdO3SJeO3SJfO3SJgO3SJhO3SJiO3SJj!/hW+!9]w%!0n2&!$Na&!/IG4A!'5U1JkQ!0ir'9bQ!0g[-FO!0g[0JlQ!0dNBVQ!+|Q1Y!x<fU!x<Fm!0eK9!/aL7Jm!0e</Jn!#O|7UQJ\!0e6%Jo!zl&J]Q94QJi!0e6/J\!+Uu,JpQJpO3eSJq!sq34!sq$r!sq-6QJh!#Vg+UQ!0e180Q!0_>B!w=-Jm!+|`$Js!0_>4Jt!v%7!0_>=!u-%!0_>,J]Q98QJg!#Rw%Jp!uv&!0_+3!s`%8!s`14QJfQ!uw0@QJe!#q:2!s%+!,J[2z!s/'1!0^t/J!sP'!s/8!#X<%O3SJ!0Eo%!#XG+!,Ho37J!/$p/!-9o1!,Gv1!1bXH!,EDV!1E#%7O2SJw!,EO2Jx!#lmC!-2&C!0\]D!#m{O!sH:!#\7\J!1EH&SJy!,BB:!v&$z!,BB,!0Yr+!#n>P!s+$!+sS-7!zJ6!|F$!1q^$3!,<8+J{!#nl'f2!,8b$J|!1\T&7\f!#NG%!#o7&1Qf2f5O2SJ}f5O2!-^Q,J}!sP43f6O2SJ~f6!0Zv+1cf4!t5$QJ~O!,9n+7!#I|$7|!,9;$!sk-6!,#v$K0!0XS&f7!-N</f7!0ZT'K0!0X@'!#pn1!s+;!#q-1!s+$!+u=-7f0!to$zp+05VO1Q1}O2!0Z{/!sB,!'AA'f5p+02]p+02_p!6n}%3dp+05LO<!#:,-!u^,!#41%<O2SK1!0[4-J\!#5b$K2!/tF$K!0_5'QK2!-2[$K4!s4$1!0[46!#4r$@!#4r0EQJd!#7Y-!0[4-wQ!0[4':OQ:PQ!0ZE,!-|FNkQ!0VA0!zN7!#5x6!0Ty%jO2SK!-m:3:sO3SK6!s=&!,Zd+hQ!0Qf2K7!t#:iO2SK8!#7+&!0Tt'n!-n9%!sf+9!sf&!s/+!so+!te+!tW+?5!0TG1K:!sd':!sm3!s/,7!s/3!t0,!tn-!0XI$!s}&;!sP?!v35!s/&i!,\y,!sq+<!tp4!s/+!sA+;!tp,!#9y'!s$A!#:6=!#9k&7!1];$7!sC83Q7m!sC%!,ZW+!/=,8l!sK/!s20!,\o&7L!sn1O4SK=!#;1C!0SSC!0Q@D!#;uV7o!#;j2K!-rdD!#;HC!-sPE!0MlC!-sr~!-sr+!0Jl[;FQ!0HN/!sdR!/?:;:O6SK?!0J}~7o!#>_&K@!tT;;O6O7SK!w#,!0IC:!#>ma!,3B-!,30%i3\4__p3pB013\!#7kA1!,Rd&6O2SKBQ1{f6Q1!0Ia$!-v]-6!,3K$1cQ;Qf8O2SKC!+_o'KD!#@0%3!#@01KEQ80Q83Q86!#>0%;!86v+Q1xQAb!-vv-:O!,Qx&4OQAd!sI$f<!-w#'!tx'?O2SKF!0H8&KFfC!s0%;\fE!sN-!,S1$1`O2SK!6oT%K!$Z9$!#?JK!s+M!#?tB!,63-!,5y%pB113\!#@4-^!#@4&!0Hf?!sS,!0Hp$f=p+02ep+02gp+02ip!5i5&Np+03lp!0Hw%45p+04Ip+05TOG!#@[-!s+$!,5p$!,6<H!0-jC!#Oy0!#AS$H!0HUDJm!0HU>!#AH$E!#AH0HQJcQ!0HP9!0HD$Z!s'$Q;fQ;gQ!0B93J\!-P@$KI!-P0$!#C+&!#By%I!0B96!tW%H!tW1IQJb!#X`5!0B9$:Q!#X8$Jl!0B9C!vY2!0B9<!#V7?I!tk1JQJaQ!#Uj4J!sL1KQJ`!#E4/!0B9,sQ!0B9';kQ;lQ!0@-4;rQ!0;a-AO!0;aQ!up'KH!0;aDJm!0;a>!uT%K!uT0!#^,+!uY/!78v,!1YC$!s0'p+02cQ!2C8-T!+Ar-!#[b'!$0J3!$E2@!#T$@!2/r$9!$0HA!#8d$!tZ+f0!tR%1126f0!#LC+!+5g19!u>/!0<C'!s8-!u6H!#<:P!0E<C9Q5E!/ov+SKJ!0_vD!szJ!$H?'!$HAC!#;L%!-%6'}O2SKK!#9?$9^!-BV$;!0D43!w0/p+05L!{T[Js!0=e4!{T6J^!{TAJ_O4eQ!0=w$J]!0=w5KL!$2@4!s`$!#gV%1QJjO3O4SKMeQKMQ!0=m1VQJmO3SKN!sV&J_Q<1O3SKO!$1B0VQJmQKOO4SKPeQKPQ!0<<1Z!+0X$KQ!0<<7Z!0<<$KR!0<<$KS!sG6dO2SKT!0<<$KU!sG6mO2SKV!0<<$KW!/l}$KXO2SKY!#lu$QQ<4QKSQKYp!0<-&KUQKXp+05O!s4$WQ!0<<$N!0<<7KQQ!$F7,5Z!#h4eVO!#h4CKZ!0=>5KR!tY&KZ!0=>5KT!sD,!0=34KV!sD,!0=36K[eQK[eQ<AQKZ!u_%<DO3SK\eSK]QK\Q<4Q!08N$!08,$!07j$<!#q[$!#Bd'!uV$WO1O2SK^!#@{+WO!04Z%K_O2SK`!wn&aO2SKbO2SKc!080FD!+Ks2!sN$<WQ!05C1!sN2!05C'KcQ!05C3!#GR/!$R;,!#QS$Esf1Q4UO4SKd!#5mB!#OpEB!#KmY<]Q4\O7SKe!sgZK@Q=wO7SKf!sg+!04E$!#KWU!,WI:IQ1uf1!#J32gQEzQ!#I^':E!2AH$SKh!yK+f4O2SKif7O2SKj!y_&:G!#I-?!#HP6!,sI-!z5&Y!#H2%SKk!+-j%!s?,!#a9$8p+03gp!05T%5OO9!yx7eQ!02<2H!yy8OQKbQ!02<Gi!{19iQ!0/55i!t:8QQKaQ!0/5H0!t;9kQ!0+^60!t<7!}h$!s/$^QK_!t<2Kk!vt-!vc$!t=6!$_p[!#Th:4Q!#?#/!0/zJ!zr'wf1QKK!0/o9f0!#4~/!5n;$!uZ?!0/|/!-X+1!0/y'[!#91eW!#91El!00{$Km!#Rf%m!00R9Kl!00{$Kn!sO&n!sO=<qO2SK!01u%Ko!00s9KlQ<sO2SK!01u%Kp!sx=BUO2SKq!sO&q!01<4O2SKreQKreQ<vQK!,M>$!,HHQBU!00\$Ks!,@0/SKtO2SKueSKvQKuQ=1Q!00F'\!wlfX!wlD!01H$KweSKxQKwQ<4!0-}+Z!tX&]!tXfY!yFFyQ=9O4SKzQ!00S-ZQKyQ=;O4SK{!s?6=O4SK|!s?6?O4SK}!s?6BO4SK~!#>8$L0O2SL1O2SL2!#>8$=GQ=H!-iV5!4C1$2SL3O1SL!/8h&3DQL!+q'$L5!/8Qy!#_-5!$W53!#j\;4Q7KO4!1]Y/1Q:6!#}ZD!/}KD!#?MD!#eY<!/|l/!#eYS!#{I/!#?fS!11{/!/~8&!#d>[!#?k&!#c|>!#aN&2!$,u$2!/:-+J{Q?<Q!/[d$8!#b-%N!#bp$!s['5!/~->!#aCH!#a1;i!#?}&L6!/~[7!sK,nf2fHp+04@p+04Tp+05_!#z:/!/;Dx!/8PL!/;DL!/<@M!/;n~!/;nm!/;DW!#|OJ!-Wb4:uO3!#|/%!#xk$L!#z0&L!#xG/SL8!#4P'!#vHD!~M;0Q;IO7SL!/i=C!/i_D!#M/E!/j%~!/j%dK?!/j%0!u^;!tP,!/ic-O8O8SL:!#rYtp!#rQIKBf7O2SL;!#rB11iO2Q!#r8+QKE!#jK%;X!2O^&7~!1;M&;YQ!1;7&f?Q!1:v09O2!#qW$x!-#h$!/ilI!s+/SL<!#6VK!#psL6S!#ps&??Q!/j%<!sS,!/j3$frp!2i5%4Bp!/j:&ap!/j:%6IOCSL=!x$$!#pb4!/C2~!/C2~!/C2~!/C2eKy!/g-$L>!/C20L>!/C23Ky!/g%-Q?E!-}v+ZQKyQ!/fV&!s1%!-}h3KzeQ<4QK{QL!#Eo$QQ!/fK&Q?JQ!/dq1FO3SL?!u+$!#Sd0?NQ!/bX1!sQ$@!sQ/!u]88|O2SLA!/bX0LA!/bX,LB!u`,!/bX/T!u`3U!u`,!/b<5K{!u`%|QL1Q<4Q?VQ!/a~,!#^W:!#^G~!#^G+!#^$D!#]a,!/bC$!#]a\SLC!ug3!#]N$KhQ!#]$+J!#]$ZSLD!#D+-[!#~7'!#]$-[!#]$&:p+03ip!/c7%5Q!#]$7?\Q!/`x2J!#W84!|Q5<O2SLE!/`x0LE!/`x3Ky!/`x0`!yo3a!yo,!/`\5K|!yo%}QL0!yo$bQ?cQL4Q!#Nk~!x&,!#NeL3!#Ne$!0P'1U!#NeD!/_FD!#Ne\H!0MTG!{e-!#Mc+!#fHi!#MO+!#43%!#MO-1wQKif5O2SLF!|+,1cf4!#MHD!#f5@L6!/`x&!#Lp+6Of=!#Lp$!#Lk%!{t/!/a1~!/a1~!/a1~!/a1~!/a1c!#E|;!#KyO!#KZD!$CC,!#HG~!#HG?L;QKDQ!#FUlQ!#EI~!#EI~!#EI~!#EI~Ky!$8;$LG!#EI1G!#EI6!/aU/g!#;v2h!#;v+!/a95K}!#;v$~!#ps%!/a-$!/F<4Z!/`v0LHO!-e='nQ!/^]-!$j,1!sz$jQLHQ?pQ!/]4'ZQ!/]4,!+yt$Q!#FI8uQ?vQ!#F90Q!/VT$!/U|$0f1Q!/Pn:\!#f>&IO!/Pn,LIO!/Pny!#>HK7K!2DD/LJ!/wWN!/P$,!sH:!$d&D!#>>9Jy!#>>0@;!#=rY!v#/@=QKEQLF!{J%f3!$`4${f4Q7Y!#=J;!#=D7!#FH-l!#FH&!s5,!/P7&fKp+05bO7!yK-!#=EwpB!/P7$pB!/P1BLA!+{Q$LKO2QLB!#Wg$!|s8PQLKO1Q!/Ow:!#o5$!/Ow,!/Oi-!sC$!/O[&!s1%!~N5~!/O[0Q!/OV'!sd%EO4SLLeSLMQLLQ!-Pg%!/NN?!-r_Dc!#sSe_O!#sSBf!/OK1!/OA6!/O<=LN!-OB$!-fa2!/Jw,!-faX@rQ@tQ@uQ@vQ@wQ@xQ@yQ@zQ@{Q!/CM1!-d2i!#_v<!s%-!#fq1!/?i'!#fz':uQ!/?N0LO!s[4!$cb'!28W4!#g`&A@!/?N5LP!#gd&!s/+O!s/4!sJ~!$bJJSLQ!#O0E;QAF!/?<5;!s627!/>Y%;O2!}1%!/?994QAE!/>u4kf;!#P8,;!$bT1LR!#k2YASQAIO7SLS!#9%B!-ibf!/92[!/8R<>O6!#QgD!/7@D!$yv]4O2SLT!$e21!t>C!/8X~!/8X7!w6Q!$b:EL!3Z='!w`:?!w`0!/8'0O8O8SLU!#V:Y!-nQGi3]5__x1!-@|$]p!#MZR!s%0wf;QA\O2SLV!-np,QQ1cf8!$y`$!/3v0Zf!0tc-LWQ1wQA`Q1{f;!/8|&LX!-ob/:!/7q'A^f=O2SLYO!/7g3<O2f@!/7d-<!sW$af>!t<,!s@&9!$@[0!#pl%Aef>!#p;'>!/7f$=!#J~$!${U,=f<O2SL!u;$!2+`$!sV$?!$dA$LZ!sW4>!u$%[f=!sW2!v9$L!$6n%{Q1U!tM%!uF'>O2!0gJ$!s7%cf<!$d5$L\Q!$d8$!$y{$G!v|1L\!tE+<O!/7tW!s+/SL]!sG>!#S9N!-sj33]pB!#s$>4!#FB&!/8<C!sW,!/8F4fSp+03;p!7t$&?!#sB&5jOJSL!#F0$!#Th?!/8M~!/8Md^!#DleZO!$9ACL_!/9O;L`eQ!s&&SLa!#G;%LN!/9O%!/6Y@L!2^I%Lb!/6Y1LceQ!s&&SLd!s{-LQ@WQ!t53VQ!sJ0!/6Y?!-wn1QA{QB1f0Q!//U1mO4SL!#YJ$!#k~&:!u@B!#l2$f!//U1LgeQ!s&'!tq,!//UwB6QB8QB9QB:QB;QB<QB=QB>QB?Q!/+~x!#8mG!#DT,!#BgD!#BH~!#BH+!/+$,!#<U~!/+$$!#<LaLVQLWQ!#;V357O2Q!#;L,!#7N~!#7N4Q!#67~!#67~!}a'!/+F9LheQ!s&'!}c,!/+FNQBEQBHQ!#3AKLf!/$H1LieQ!s&'!tQ,QQ@RQ!-}^=Lb!-}^1LjeQ!s&'!-}^$LN!$gu4!-\D+L_!%oc$LkeSLlQLk!%pnW!-yu0!-yj>!-y_0!%qN%^O2Q!-yZ,Lm!s,%nQ!-yU'Kt!#cM%!#;6^[!#;66!-zL&LoO7!v%&pdQLp!%rf7Ln!t[&!%rf$`!t]`\!t]7SLq!%s`5]!%s`+7!-vC&!-{1?!-{%'!-zy'!-zq'!-zi'!-za4!-zY&g042gQJ^Q95O2Q!-vu;LrQBqQB!ui$!$TvIKsQ!-m++O3SLs!%uB2!-kL-J^O4SLtQ!-i\%LuQKO!zv&!%tn6!sF$O4SLvO!%tn<!yl8Lq!xu+wQ!%u2+Lv!%u2?!-et4a!#Bte]!#BtEx!$zV&3FSLyf1!}b6LnQLwO7!%vw8LxQC@QLuO1SLz!%vw>LzO2!%vw&L{!$n8%!-^,'c!-O;%L|!#9i,!%n'0^QLxQLu!-Mm<a!%|',O5SL}!%sy3LxQCK!t{&~O!%lM%L!sc$^QCN!s@%M0!%wPI!wo%b!wof^!woEM1Q!v~0L{!%zZ@M1!vJ5!%zZ5M1Q!v$,M1!sb&!ux9Q!-WWNd!wS&a!wS%M2!-Q'[b!-Q''`!-Q'+`!-WWA!<7#&!%fl,J!/fy$!%fr$!-WW&d!-WW9d!-Q'JM3f!-fi3d!y%f`!y%F4!y%4!|d2f!|d&M5!y@<aQM4!y@5M2!y@54!y@/4!sb&0!%}E8!u~%e!u~fa!u~F6QLz!%~Z,!u~,YQCVO3SM7!uu<bQM6!|76S!%~h3M6!uu/6!sb&!uu1!|/Ph!|/&!<2O$SM8!|/\f!|/+d!|/,d!|/Bg!|/Jh!|/:!<20JSM9!-h>-g!y%fc!y%F:QLz!&'1,!y%,!-i7&j!|%';!y2<e!u&&h!u&fd!u&F<!}>68!zG+!&+]&M<!zG/<!tw%!zG3!ul3cQC`O3SM=!uc<!-kq,!ucde!ucF>!}+6!&/B+!&-$&M>!uc/>!tw%!uc0!}&Pl!}&&!<1=$SM?!}&\j!}&+h!}&,h!}&Bk!}&Jl!}&:!<0vJSM@!&14$!xo,!-j[&m!{]'A!xx<i!xx&l!xxfh!xxFB!{]6?!xx+!&2`&MB!xx/B!tw%!xx1!u;/!-lp,!u;di!u;FC!{56!&4u+!&3u&MC!u;/C!tw%!u;-!{3O60!{3&!</^$SMD!{3\n!{3+l!{3,l!{3Bo!{3I60!-O$90!{3LE!&7%-l!xG&o!xGfk!xGFF!z\6D!xG+!-mG00!tbfl!tbFG!y\/G!xr%!y\0!zD/!&:;+!&9S,n!-iB1SMH!&9E8!sd/!ua/1!uafm!uaFI!-ni&MJ!ud$I!u4%!-ni:!&;E,!&:j$!-p@&!#5D$!&:Z$MH!&:ZA!&9q,@f0Q!-kY'!v?$!&:M9!&<4,!&:M$!-oa&!-l6;!&;h,A!-iA0!-kw4MK!-kw40O1O1SMLO2SMMQ!-kr0MLQ!-kr0D7Q!-jz'0O1fM!-jz5!um/!&<`1MM!yA-NQ!-jr$!-jm$!sJ%D3!-jc%0!-jcX3QD9!-TS%1QD3O2O<Q!-jCg!4;j$6!-HK$=!tp%!$FT,!$f//_!%9S1!&o8'!-AG=!sZ3!-AG,=O2SMO!-AG&<O2SMPO6!&p6/DJQ!-a>$!-hl0QDLQ!-hV'!-hD'!-h,'!-gn'!-gW'!-g@'!-g%P2!-g%,!-fy1MQO!-fy%Q!-ft+MQ!s9'XQ!-c}S2!-kP&!-cz$MOQMPO6fU!-czFD>O8Q!-cbCD^!#;I'!-_=-!-_+-!#:G7!-^C,2\Q!-^+<!#:3&!-b5=DkQ!-a_Z6f0QDl!-d`;7!#<^-!-a--DcQ!&?f'!s<-dQDv!uM+DfQDy!-`S;D[Q!-`%<!9A#%6!9A#&!#3$%!-_~$[!#5;&!ufV5QD[!~Q&3QD@O2O<SMR!uT$\!ut-QD[!v<$O3SM!%Tt$!-_U:[O5SMT!sg$!-_=,!&r{$!&B}%M!%U=,!-_-'!9A1&SMV!sA'x!sA,[!sA%WO2SMXO2SMYO2SMZO2SM[O2SM\O2SM]!-^v&MRQM]!-^v%\QM\!-^v$MSQM!w&$!+`m%[Q!-^k46!-^k&M^!+dZ/[Q!-^`46!-^`&M_O5SM`!sU17!sU6!-^U$MaO5SMb!sU1:!sU6!-^J$McO5SMd!sU1=!sU6!$60$MeO5SMf!sU1@!sU6!-^4$MgO5SMh!sU1C!sU6!-^%$MiO5SMj!sU1F!sU6!&Ns$MkO5SMl!sU1I!sU6!-]k$MmO5SMn!sU1L!sU6!-]`$MoO5SMp!sU1!-]U3!5YX&SMqO5SMr!sU1R!sU6!-@;$MsO5SMt!sR-U!sR6!-]?$MuO5SMvO2SMwO2SMxO2SMyO2SMzO2SM{O2SM|O2SM}O2SM~O2SN0O2SN1!+gB-4!zN&M^Q1jQDAp+01F!$x<~!$x<z!-]A$O!$oUk!$x94!3lG%^O2SN!$o7^!$9['5!%=G&N3!$xD/65!$xD&Tp!1pR-5kO9SN4!#?[/!#@'$EhQ!-[q2dO3SN!1]+0EleQDBQ!/&9-E!,zP3!s%%Jv!$Mt1!$^G$!$L|1:5O4O4SN6!x|C!&C9E!&BM|Jy!%]<$N!$Fq+!-Y=$!$1/[!&AV3!&A=,!2jg$4O2SN8f4O2!1/y$xQJ|QN!}n%N9Q:FQ!%DK$7O2SN!&=`,N!'6Y%?!0Sq'Q?=!-YO$N;QN!#=Q%!$0zU7f0QN3!yz3!&?Y&Tp!0QN'!y~+!&?R0E~!/$:'!'Jd$M`QN1!#3N/4Q54QM_!#3N+B!#3N~!#3Nz!-Yo$!#3N~!#3N%bO2SN=!#3NZQ!~f8F4QF5Q!~U2F7!~U4!-W<&!~U>!~3~!~3P!}l-F:!}lt!}B%!}80=!}81N;QN=!},]Q!|V2F;!|V3bQN0!|V07!|V$a!|V%f}!|S~!|S}=!|S~!|S/eO2SN>!|Sr@QFA!|S4C!|S5E!|S~!|S}F!|S~!|S+>!|S5>!|SnG!|S3dQM~!|S0:!|S$c!|S&y!|S~!|S}I!|S~!|S/hO2SN?!|SrLQFM!|S4O!|S5Q!|S~!|S}R!|S~!|S+?!|S5?!|SnS!|S3fQM}!|S0=!|S$e!|S&u!|S~!|S}U!|S~!|S/kO2SN@!|SrXQFY!|S4[!|S5]!|S~!|S}^!|S~!|S+@!|S5@!|Sn_!|S3hQM|!|S0@!|S$g!|S&q!|S~!|S}a!|S~!|S/nO2SNA!|SrdQFe!|S4g!|S5i!|S~!|S}j!|S~!|S+A!|S5A!|Snk!|S3jQM{!|S0C!|S$i!|S&m!|S~!|S}m!|S~!|S/rO2SNB!|SrpQFq!|S4s!|S5u!|S~!|S}v!|S~!|S+B!|S5B!|Snw!|S3lQMz!|S0F!|S$k!|S&i!|S~!|S}y!|S~!|S/uO2SNC!|Sr|QF}!|S3G0!|S4G2!|S~!|S|!-G;$!|S~!|S$C!|S5C!|SmG4!|S3nQMy!|S0I!|S$m!|S&e!|S~!|S|!-Gc$!|S~!|S'xO2SND!|SqG9QG:!|S4<!|S5>!|S~!|S}?!|S~!|S+D!|S5D!|Sn@!|S3pQMx!|S0L!|S$o!|S&a!|S~!|S}B!|S~!|S/{O2SNE!|SrEQGF!|S4H!|S5J!|S~!|S}K!|S~!|S+E!|S5E!|SnL!|S3rQMw!|S0O!|S$q!|S&]!|S~!|S}N!|S~!|S/~O2SNF!|SrQQGR!|S4T!|S5V!|S~!|S}W!|S~!|S+F!|S5F!|SnX!|S3tQMv!|S0R!|S$s!|S&Y!|S~!|S}Z!|S~!|S-72O2SNG!|Sr]QG^!|S4`!|S5b!|S~!|S}c!|S~!|S+G!|S5G!|Snd!|S/!|J/U!|J$u!|J&X!|J~!|J}f!|J~!|J/6O2SNH!|JriQGj!|J4!$C'4Gn!|J~!|J}o!|J~!|J+H!|J5H!|Jnp!|J-!%w@+!s$1QMSeQ<4QMTQMZ!$UA/!-:`7[!-:`-NI!s@1!-:`+NJ!s@1!-:`,NK!sA1!-:`1NL!sE1!-:`+NM!s@1!-:`+NN!s@1!-:`+NO!s@1!-:`+NP!s@1!-:`+NQ!s@1!-:`+NR!s@1!-:`+NS!s=-!-:`2NTO2SNUO2SNVO2SNWO2SNXO2SNYO2SNZO2SN[O2SN\O2SN]O2SN^!$RD0!-:`/Ap+027!#5F~!#5Fz!-:g$!#5F~!#5F$5:O2SN_!#5FpH<QH=!#5F2H?!#5F3!-84&!#5F~!#5FtHB!#5F~!#5F&_!#5F4_!#5FlHC!#H?1NIQN!/]p,4!-8+0!|V$3!|V~!|V}E!|V~!|V-61O2SN`!|VrHQHI!|V4K!|V5M!|V~!|V}N!|V~!|V+`!|V5`!|VnO!|V3JQN]!|V0!-5P-Ap+01o!|V~!|V}Q!|V~!|V-3?O2SNa!|VrTQHU!|V4W!|V5Y!|V~!|V}Z!|V~!|V+a!|V5a!|Vn[!|V3KQN\!|V0!-2|/!|W$k!|W~!|W}]!#:/~!#:/,:O2SNb!|Wr`QHa!|W4c!|W5e!|W~!|W}f!|W~!|W+b!|W5b!|Wng!|W3LQN[!|W0!-0H3!|[$g!|[~!|[}i!|[~!|[/=O2SNc!|[rlQHm!|[4o!|[5q!|[~!|[}r!|[~!|[+c!|[5c!|[ns!|[3MQNZ!|[0!-,l-!|V$c!|V~!|V}u!|V~!|V/?O2SNd!|VrxQHy!|V4{!|V5}!|V~!|V}~!|V~!|V+d!|V5d!|VmI0!|V3NQNY!|V0!-'8-!|V$_!|V~!|V|!-'?$!|V~!|V'FO2SNe!|VqI5QI6!|V3I8!|V4!-$d&!|V~!|Vv!-$;$!|V~!|V$e!|V5e!|Vn<!|V3OQNX!|V0!-$\-!|V$[!|V~!|V}>!|V~!|V/KO2SNf!|VrAQIB!|V4D!|V5F!|V~!|V}G!|V~!|V+f!|V5f!|VnH!|V3PQNW!|V0!,~$-!|V$!'@$%QLCQLD!xg:IQIJ!xg4L!xg5N!xg~!xg}O!xg~!xg':J!xg4!652X!xg:P!xg3QQNV!xg0!,{/-!xg$S!#6?~!#6?{!#f,~!#f,,6QO2SNg!#6?qSQIT!|V4V!|V5X!|V~!|V}Y!#6?~!#6?&g!#6?4g!|VnZ!|V3RQNU!|V0!,y/-!|V$O!|V~!|V}[!|V~!|V$:!$8zqI^QI_!|K4a!|K5c!|K~!|K}d!#9{~!#9{&!$8z4:!$8zmIe!|K3SQNT!|K0!,vf-A!,j]0!|K~!|Ktg!#9{~!#9{,XO2SNh!|VrjQIk!|V4m!|V5o!|V~!|V}p!#9{~!#9{&h!#9{4h!|Vnq!$Kv9!,t25!|S$J!|S~!|S}s!|S~!|S/\O2SNi!|SrvQIw!|S4y!|S5{!|S~!|S}|!|S~!|S+i!|S5i!|Sn}!$L#GT!,qV&MYQ!,qV-7!,qV$!,q@$nQDqQ!,pP&MUQMXQ!,pK77!&8#d63O!&8#BQJ3QLr!,qH+!,Cz'7:!sj-!',l,!,8Z&y!,D12SNjQ!,q|'NjO2O6!%~w+NjO3!v1'!t044!t0/SNk!t3<SNlO1Q!,u=-!&#v&!yA$Fg043o!ut$!t5$1PQN!<n%-!&N2%Q1PO2g044L!tN7g044nSNm!'-;1!uw,!35c,!sE'O2QNkO3!uH,5!sY02TQ!sv/6!svA!<6;$!vX%1JfH!1bh$Nn!vW+f1!wL>!&-#%u!sQ&!ww=Q!3,`%13Gf1!tk,7!tk1!tT$Nn!1i<$!'V63!9S&$O2SNoO!'V6,NoO!'V6~!'V0:3y!'UsN!'@?@YQ5E!3nn,!#:kB!'AJVY!'A?Q!'?g\!4$k,4!+ed-!s`@F!tm1!#7gJ!#7U'{f!3t@,QKgQ?!3l7'!zP+!'%$&!#7?9!'Wm-6IO!'Wm-6IO1fAfhp+06?!4P8~!4P8$pB013!'+H$E!,yp$!}l37!|>1!&8V+;x!sc3n200212F0!,Ta2f2O1i3^2b!'&K$!tP%FO8!-$s%!s;$GQ<4QMVQMWQJ6Q!-$:8!sO$H!s+$ISNp!s/$!,Xj~!,Xj~!,XjP!,Xd,QJ9QJ:QJ;!+ud,1Q!,tK2!,}B&J>QJgO3SNqO3SNrO3SNsQ!,M|1Nr!,JJ/J=QNq!,MC5MQ1Mf0Q!,xT3!,L[8!,xT=!+ls$=!+uI0>!,L[5!,xT3!s`%>O4eQ!+m:DNsO3O4SNteQNt!+m:%!+m&-JDO3SNu!+m&5NuO4SNveQNvQ!+gd$!+So$!+RK$!'^V$!',V\JGQ!'+c%NwQ!''P+NxdQNx!''P7Nw!''P1!'&VBLrQJLQBVQ!'$A4LtQ!,ux%NyQNu!&Bl%!'$06!sF$O4SNzO!'$0<NwQ!'#l/Nz!'#l?!&~>9!sl$!&~>@NyO1SN{!&~>>N{O!&~>'N|Q!&~#BNy!&U11!&}e;!tJ%}!&}e5!s@%~!&}eIM1Q!u80N|!&|PC!ts4!&|P8!tk,!&|P&!tc:Q!&yD0M4!t`4!&wpB!t`4!&wp8!t`-!&wp%!t`4!tR'6QN{!&v[,N|Q!&vMB!v45!&vM7!tR-!&vM%!tR2Q!&sA&M:QN{!&r+,N|Q!&qm?M<!u~6!&pX7!tR-!&pX%!tR3!t@,!&pJ>M>!ul6!&o57!t@-!&o5%!t@0Q!&l%&N|Q!&kj?MB!uZ6!&jU7!t@-!&jU%!t@1!s~/jQMC!u@6!&i@7!s~-!&i@%!s~-Q!&f42MF!t~6!&dw4MG!s~/!&cb%!s~/!tf0!&cb<!,sk,SO0!&cbD!&b=0!,v%;!&b=1!,w5'!wo%!&b=$O0!&b=P!,tw'!tr$!&b=I!,w;'!,uT+MKf0Q!&a@'JK!&a;,MQJYQ!,tu'!&a6-MNQ!#C1~!#C1~!#C1b!,to~!,to'9!#K9$!#I,&!,toV!u$$[!u$$10212F12L!u&%13O1112!4lI$F!s+$L!u69!88[\7fO<Q!85|8ei3_3Hl!-H?$_!8;q/LO!'x;$6i3`2Lw!sH$`!&}AO!:J}%5!:J}`5!:J}'5!:J}=5!:J}J89!8:$O!:Ji95!:JiJe!8\o+KO1O1g045R!s4'6i3a3F!#gp$3ai3b3F!#Rk$3b!-N1Dc3F!#SF$3c!sSEd3F2!&nG$d!sSEe3F2!'D>$e!sSEf3F2!ud$3f!sSEg3F2!'mC$g!sSEh3F2!,~3$h!sSEi3F1!4#[$i!sSEj3F1!'Y:$j!sSEk2F!t#%k!sREl2F!s~%l!sREm2F!v%%m!sR?!-T|$n4L2!x-&ni3o4L21!y>%o!t6Ep4L20!td%p!sTEq4L2!s4%3q!sTEr4L19!xl%r!sTEs4L18!u<%s!sTEt4L17!u\%t!sTEu4L16!u\%u!sTEv4L16!u\%v!sT'0!sT<w4L1!zH&w!sTEx4L11!v2%x!tXEy4L10!v2%y!sTEz3L9!v1%z!yKE{5HSPL!#<X${i3|4_H!tf&|i3}4_H!'w^%}i3~2Ho!s2$~!uV+0!tR:402E!sR$40!sRE14_H!41s$41!vXD423_H!|y$42!sSE33_H!x^$43!sSE43_H7!sS$4!sSE53_H!w'$45!uXE63_H5!sS$6!sSE73_H!xZ$47!sSE83_H3!sS$8!sSE93_H!xJ$49!uWE:3_H!xi$4:!sSE;3_H!x0%;!sSC!tuE<2_H!sr$<!z}+!sR6!z}$4=3A56pB214=i4>3A!5QW$4>i4?3A!5U`$4?i4@3A0!s@%@i4A3A0!s@%Ai4B3A01!s3$Bi4C3Z!sg&Ci4D3Z9!s3%Dp!#E$%213Xi4E3C!sL&E!vk%i4F3SST!s3$F!vKEG3SPB!sS$G!sSC!wFI!w?I!vq1!tm=H3SSS!sS$H!sSEI3RTC!sS$I!sS?!ws%J4B47p!vX$Ji4K4B47z!s4$Ki4L4B47S!s4$L!sv$8i4M3AS!|r%M!yLEN3AS!|r%N!sSCp!{i10!wB~!wB&i4O3AS!|]%O!woe!vm%P3HFK!vP$Pi4Q3HHI!s3$Qi4R3Hfl!s3$Ri4S3HKF!s3$Si4T3HIN!t/$Ti4U4HOU!zu%U!w#EV5Hstrm!sU$V!ugEW3H!{L&W!sSEX3HHD!sS$X!sSEY3HPV!sS$Y!sSEZ2HW!sR$Z!sRE[2H!{_%[!sRE\3Hsp!sS$\!wpC!sL$!{-%7!z3H8!{#ii4]2Zs!sR$]!{S~!{S4!sL$<!v4H8i4^2MP!s2$^!w;E_2M!wg%_!tRH9!sLH!#6]~!#6]5`3Hsc!sS$`!sS'!#B|;4a3HS!#=u$ai4b3HRZ!s3$b!xiEc2H!}4%!#O^+!#<3;d2H!{1%di4e2Hw!s2$ei4f3P!#Lp$4fi4g2P!s2%gi4h3P!#N`$4hi4i2P!#?;$ii4j4HSP!#7f$ji4k3HFR!s3$ki4l3HAF!s3$li4m3HDI!s3$mi4n1Y!s1$!9$<$@i4o2m!t+%oi4p5regs!uM$4pi4q4reg!{:%qo").
Qed.

End Walk.
End FXG.
