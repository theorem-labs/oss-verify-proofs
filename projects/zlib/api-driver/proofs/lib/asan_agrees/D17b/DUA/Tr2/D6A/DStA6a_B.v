(*              speed edits (claim               ; PROOF ONLY, every statement unchanged;                      ):
   div_lia0 / side_closer with keep_arith first (           's fix) and the OPEN-ASSERT split of the one symexF run
   (symexF_open / ob_* / run_gen_open word for word from the placed DStA6a_2,              ); ob_acc / ob_rg / ob_sc
   CUT into their parts (DStA6a_2's ob_X_cut / ob_X_one; 22 / 16 / 31 parts, counted by a      ), one sentence per
   part, highest goal first; text-local LiaFastL after the last import (     step 3). *)
(*                     (claim               ;                                   ): D17b/DUA/Tr2/D6A/DStA6a_B.v, the r2 port of
           /       D17b/D6A/DStA6a_B.v (replay-free by grep -c) through           's relabel_a1 + repath_a1 and my w9_fix pass
   (stage md5             ). EDITS (                , counted): RETARGET of the image range, 1 x the 11-15 literal range
   (its img_lo and span as numerals) -> `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)`, r2 DeflKitF6a's form (as
   the placed DStA6a_2); the other decimals of that value are numeric bounds and stay; the Zify flag Ltac is #[local]
   (                  ). Every other line is the relabelled 11-15 text. *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the inline read_buf's tail after adler32 (rbt1aA: +0x734 -> +0x19c): adler = the checksum, then next_in / total_in / next_out / avail_out / total_out (DStA6a_9's tail). Kit: DStA6a_1's (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_B () := KReplay.lz_vm "#%I>C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DStA6a_1?DSTORED_FRAME6a!t'p<!t',!t$i:!u~&A6a4AF!t|r4SPLA!sxo93RBR!z]25Logic3and!zx4!sA%2eq00C8!zpUPropExec4getrK!|FD!}[>1Z!}T/!tj-4True01C9!tlT2E1:SymEx2Expr2zw!sjY8DSLayout6p_strmC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!sC=sub!sC<2lt!vr@1!s`>eC!#4Rq:cs_next_in!t%s7ds!wC%!s~e6ZIface7arr_le!txt8cs_input!t#s;cs_total!v}v<cs_avail_o!u/u<!u/+out!#4-9x00I!}TU4LibA5ExecF7mstepsF!#;Bh6Segs6a8s6a_segs!#5r_mkst!tcn7s6a_rom!#9+o8rb_tower!u`V7CatExec6wbytes!#C~:?!s<26BvBase=Z_to_le_!sc$K!#B7:3nat!#8p3!sE21!#=1o6HREGSA!#9'U3D6A4K34!s'%!#9lX7BitsLib2BR!#CSqF!#:C=mul!~\s>ds_lit_bufsize!uCrRZ!t~s9ds_window!#:bvprev!s~whead!v$x_!w{$!#8`rds_hash!t'%!|-`6BR_out!#Caa;dsl_scalars!sqb:dsl_arrays!vUf9TreeM!s0$tree_len!toc9dsl_pend!#4HY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#M]7notK!#UUB2!v2`5cell!xUc8p!#4ul!#GY-get!#M^dprev!slehea!yO[Z!~W'z!~Wd!sq'9zsl!#Ip%!#;&e<DeflBlkApi6a:zsl_outA!#V|h!#<-+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_fact!yfc6zp_out!#C3;6of_natC!#4:;length!#U;vout_!}x]!uW'5zp_in!wGq5dsh_K!szq9dsh_flush!s~g!#b,,6dka_hiC;!s|a7!vm%A:HIGHMEM_LO!twr!{=&s_amem!t}k8amem_rng!y]V3D6S3DS68ds6!#>6^!zI'8z!#>~&!#PPfRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rw!#4+h8!vn%E1<shbase!xb%!#Dk75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOT!#HH;4list02I!u1Y5!t5$4cell00K!sje1C!#or?7Z_to_bv!w}j5!v<$!v9B1!wWp;rt_!sO$mem!t#p:rt_l!#8o$!#MZ_!wN$!|wk7A_SHGOT!svpVAR!#7pkSHB!vLY!#uw,6szwrap!#nuv!#mq$in!$%m;4bool00!#bw<ltb!tgsCds!#UC-_!#b|j7TrApi6a6ubt_S8!#F^qUBT_!#f?<6modulo!#B0Y@DeflSlow6_1_free6wf_wsz!suolbs!v0q8!#\/$_iI!#~|<0C4!vO&9micromega;ZifyClasses;rew_iff_rev!#=N2Peano2lt!siB5mkrelI!#n^?!{F44Znat5Nat2Z6inj_lt!$%972eq01I!tN5:ZM!tY,!sw$!vl$!$3e=!#8Y$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!#6Y@1!sxA=!sx0C!xo<4find!#Vp;3fs!#W5,5Lists7ListDef3nth!x;=prod00!#3n^!#[n%_free3ZRFK!t:A1!u;=snd!#CD@;bv_unsigned!#4zqapart_ij!#=cYFillWinMem5!sp$!vok:zr_!#UY%!#gtl3arr!v]g4DS6a9ds6a!$2@$!syq!#AIv7ds!s~%!#i2e!$6-&!sqa<zsl!$2{+!srf!te$!#w>\!sr'=zsl!$3_,!ssf!$3O'!ssb9zsl!$Gr$!sogadler!y}s8cs!t#&!#?;66eq_ind!$4H^3rdn!#uaC!$?$<7add_0_!~ch!$1+&5=zext32_smallA!#@w?2!#@YE8!sJF5!#>xD2!#>xH3!spE7K!#<O96Forall!#XQW2E16!#Oo$8sidecon!#<|X!sn/c_deno!|uZ9!sl%Tac3mkE!#=B<app!t/c6NoVa!#|\Z!sm,2F0!uadF0'K!x'i5!snY!#Ud,4expr0:!snj3!snj2!snj1!w-j1K!$];?5Instr;branch_!sX&!tHi3!sn`6!#CT$!$SW-!#JU72!uVT2!#G8g!#]n$Sym6sh0_rd!#7+E3!sJF6!#6^D3!$K#8or!#5gZ!$VA-ed!$F[Rbytes_le_to_Z!#=^78!#=^$_r!#;2?!#9PE4!#4nb=symex_read_le!#;8H!#>\<9mod!#=\$!#?#<div_mo!#^M<=mod_pos_boun!sMBneg!sM25!tu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#RP;:comparison!#c}=7!sL%!vj7!#[B:!#?PD5Psatz!{r8!sO8!sxL4!yz>3Pol!$`MA3!t6K5!sOK7!vVN1!#3EE7!|SE5!#3E75False00C>!#5rd!#Fh&B3FXG4WalkAshadow_!#V;$amem!#c2A9and_morph!sOB6eq_if!$@V88!#d^$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#e\Dapp!#e==9is_nonneg!sp69SatDivModCZ_div!sP&!sWJmod!sW2!~5;>pow_pos!sNC:pow!sJ&!#IlB1!#H|_9scs!#H}h=!t^%_of_rev!#iD73and!t~[!t7,7pins_okI!#D?h!#=sevv!uJc8vb_go!#KSe8f!soj7rg!so$I!#ECf!#P``7flat_ok!sk`6sok_ok!#BdJ>Riscv!sE+8store!tR\!vu,>!#A`$!su'!#9&2!#sy%e!#s7Ee!#5gA7!#u0%!#y$<to_na!~Vd8!y?&!z0W!$kL,6acc!#b`X!sk-<rng_acc_litZ!#<ax4FRzd!t%y3FRz!t$|f!v,|s!v,}!#4tY7!z[%F7accs!}k\!sl'8run_accs!#c4n14dsCA!}2c;entry!#h[^!u['<symexF!#yH%!#6g^9sym!%31%1!#ZRi<!snj4!#:k`s!w4$!$=|W!sl51I!w'j!#<J`3run!%7w=N00!#{X@5bv_eq!#=u`regs!#=ud_reg!#A+c6reg!#u^[!#As,chang!$hjZ!sn-sr_pi!$k~Z!v9&5sr_id!v|ainv!whc4s_pc!sh`9mem!#Kr^!v-+_log!{=A4BvWf!#8>n6>!%$6&_sx32AC3!tM%7tactics<f_equal_help!$7q9x!$-:3!#a>+tra!y=b6s!$khZ3!%$C&8K34A_via!sk_9!sk$refl".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_5 DStA6a_6 DStA6a_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6A Require Import K34A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
(*      step 3, text-local (         speed edit, as the placed DStA6a_2 l.41-43: the single side-condition parts still
   near 2 s u spend their time in lia) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 320).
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
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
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

(*            's speed fix (    , proof only; as the placed DStA6a_2 l.105-127): keep only the Z-arithmetic facts
   before a whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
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
Proof.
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
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(**     OPEN-ASSERT SPLIT (              r2 port; the method of                       "ENGINE ROWS", here for
    E1.SymEx2F's symexF): symexF_open is symexF word for word with its six side-condition asserts left OPEN, as goals
    1-6 (scs, pins, vb, fb, rg, accs; the walk's main goal is 7). ob_sc .. ob_acc are symexF's own closers for them,
    word for word; ob_side is what run_gen / b2a_runA applied to the goals symexF left over. Use: one sentence for the
    run, then `6: (ob_acc; ob_side). 5: (ob_rg; ob_side). 4: (ob_fb; ob_side). 3: (ob_vb; ob_side).
    2: (ob_pins; ob_side). 1: (ob_sc; ob_side).` (last first, so the numbers stay put). *)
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
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs dsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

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
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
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
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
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
Local Abbreviation HREGSA := (DStA6a_1.HREGSA S flush sp).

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
  pose proof HSPL as (L40 & L48 & L16 & L24 & L32 & L72 & L64 & L104 & L152 & L176 & L96 & L160 & L8 & L184
                      & L120 & L112 & L0 & L208 & L80 & L128 & L144 & L88 & L136 & L56);
  unfold cell in *;
  pose proof HRG as (Q27 & Q25 & Q23 & Q9 & Q26 & Q24 & Q20 & Q2);
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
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
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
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

(* open_m without the loop-head registers (the inline flush_pending has its own) *)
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
  pose proof HSPL as (L40 & L48 & L16 & L24 & L32 & L72 & L64 & L104 & L152 & L176 & L96 & L160 & L8 & L184
                      & L120 & L112 & L0 & L208 & L80 & L128 & L144 & L88 & L136 & L56);
  unfold cell in *;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let T := fresh "T" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGRm x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

Local Abbreviation RBR := (DStA6a_9.RBR S p sp).
Local Abbreviation rb_tower := (DStA6a_9.rb_tower p zp).


Local Ltac rb_pre HDI HAF HSPL :=
  open_m2 HDI HAF HSPL;
  let HB' := fresh "HB'" in let HRZ' := fresh "HRZ'" in
  pose proof HDI as (HB' & HRZ' & _);
  let Hsc' := fresh "Hsc'" in pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (Hsc' & _);
  let Zs' := fresh "Zs'" in let HC' := fresh "HC'" in pose proof HRZ' as (_ & _ & _ & Zs' & _ & _ & _ & HC');
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in let Ein := fresh "Ein" in
  let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC' as (Lw & Lp & Lh & Ein & Eout & Hao & Hol);
  let C0 := fresh "C0" in let C48 := fresh "C48" in
  pose proof (ds6a_strm _ _ _ _ Hsc') as C0; pose proof (ds6a_wrap _ _ _ _ Hsc') as C48;
  let Z0 := fresh "Z0" in let Z16 := fresh "Z16" in let Z24 := fresh "Z24" in let Z32 := fresh "Z32" in
  let Z40 := fresh "Z40" in let Z56 := fresh "Z56" in let Z96 := fresh "Z96" in
  pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs') as Z0; pose proof (zsl_total_in s6a_segs _ _ _ _ _ Zs') as Z16;
  pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs') as Z24; pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs') as Z32;
  pose proof (zsl_total_out s6a_segs _ _ _ _ _ Zs') as Z40; pose proof (zsl_state s6a_segs _ _ _ _ _ Zs') as Z56;
  pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs') as Z96;
  unfold cell in C0, C48, Z0, Z16, Z24, Z32, Z40, Z56, Z96; rewrite Z.add_0_r in C0, Z0.
Local Ltac rbt_fin :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    rewrite ?szw_subA, ?DStA6a_6.le_bytes_sx32A in Hms;
    try replace (zw strm) with (zw (strm + 0)) in Hms by (f_equal; lia);
    repeat match goal with H : ?a * 2 ^ 32 mod 2 ^ 64 / 2 ^ 32 = ?a |- _ => rewrite H in Hms end;
    try (match type of Hms with context [?I + ?n + ?l] =>
           lazymatch n with cs_next_in _ => replace (I + n + l) with (I + (n + l)) in Hms by lia end end);
    exists R; split; [exact Hms|]; split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr | k34A_chain]
  end.

(* the shadow byte of an address inside one amem_rng region is apart from any range inside another (or the same) *)
Lemma shadow_apart_amem : forall a n b k x lo hi, amem_rng a n -> amem_rng b k -> a <= lo -> hi <= a + n -> b <= x < b + k ->
  x / 2 ^ 3 + 2147450881 <= lo \/ hi <= x / 2 ^ 3 + 2147450880.
Proof.
  intros a n b k x lo hi Ha Hb H1 H2 H3. unfold amem_rng, SHB, HIGHMEM_LO in Ha, Hb. change (2 ^ 3) with 8.
  destruct Ha as [A|A]; [right | left]; destruct Hb as [B|B]; Z.div_mod_to_equations; lia.
Qed.

(* the walk's shadow-against-store disjointness side goals, closed by shadow_apart_amem before any lia meets them *)
Local Ltac shd_close :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?x / 2 ^ 3 + 2147450880 =>
      match goal with H1 : amem_rng ?a ?n, H2 : amem_rng ?b ?k |- _ =>
        apply (shadow_apart_amem a n b k x lo hi H1 H2); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
      end
  end.

Local Ltac side_closer ::=
  try solve [ assumption
            | shd_close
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
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].
(** * zlib 1.4: +0x734 (adler32's return): `+0x784 sd a0,0(s8)` (adler = the checksum), s4 / s8 reloaded (flush,
                                                                                                       *)
Local Ltac ob_side := side_closer.
(* the three classes still over 2 s as one sentence, CUT into their parts (the placed DStA6a_2 l.495-510, word for word):
   `j: ob_X_cut.` leaves the class's K parts as goals j .. j + K - 1, then `j-(j+c-1): ob_X_one.` in chunks *)
Local Ltac ob_sc_cut := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac ob_sc_one := symex_auto; ob_side.
Local Ltac ob_rg_cut :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac ob_rg_one := try (split; [lia|]); try (split; [lia|]); symex_auto; ob_side.
Local Ltac ob_acc_cut := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac ob_acc_one := try symexF_acc; ob_side.
Lemma rbt1aA : forall regs m1 m Y len v,
  DI m1 m Y -> AF m -> SPLA m -> RBR regs len -> getr regs 10 = zw v -> getr regs 24 = zw (strm + 96) ->
  getr regs 20 = zw ((strm + 96) / 2 ^ 3 + 2147450880) ->
  0 < len < 65536 -> 0 <= v < 2 ^ 64 ->
  0 <= cs_next_in (ds_strm Y) -> cs_next_in (ds_strm Y) + len <= arr_len (cs_input (ds_strm ds)) ->
  0 <= cs_total_in (ds_strm Y) < 2 ^ 64 -> len <= cs_avail_out (ds_strm Y) < 2 ^ 32 ->
  0 <= cs_total_out (ds_strm Y) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x734)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x184)) : word)
              (rb_tower (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 v)) Y len) s6a_rom)
    /\ HREGSA R /\ K34A regs R.
Proof.
  ltac2:(KReplay.run1z (kr_t_DStA6a_B ()) [] "#?d/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1CQ1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007=S1Eg008ZS1Ff4f3f2O<g00:4S1G!s]:Q1EQ1Ff4O8g00;HS1H!sO%!sF$5flush!sN$f5O5g00<Z!sn-spf8f4!s>$=kS1Ig00>FS1J!uh%>`S1Kf9g00?aS1LQ!vr$@DS1M!v`$1Q!w0%NO1S1OO1S1Pg00@bS1QO3S1RO2g00A>S1Sg00BBS1Tp,1p!vW%UO3Q1IQ!t8$Q1Kf9Q!t-$Q1M!s~$1Q!w_%VO1S1WO1S1XQ!s|%YO2Q1Sf5O1!shA2!tk&ZO1S1[O1S1\!sh&]!shG!tG$^!sX&_!sX$g00CHS1`g00CeS1aQ!uF'g00DBS1bQ!v6&!yp&c!tY'!s6&dO2S1eO2S1f!sP'!s%M1!s%O!t?&gO1S1h!s2%iO1!s$3S1jO1S1k!s@5!sJ/l!s,%mO2S1nO1S1o!x$D2!tS/pO1S1q!s2%r!vn&s!vn$p,1S!x4F!sg$tO1S1uO1S1v!sj&w!sj$Q1mO1S1x!slA!z_$yO1S1z!sd&{!sd&`Q1ap,1SQ!w_%|Q!u_%}O1S1~!s{>2Q1qO1S20O1S21!s{%22!s{'!sx%M!x,1!s++2Q!tZ$23O1S24O1S25!w9026O2S27O1S28!tQAVO1S29O1S2:!tQ&;!{B0!s]4c!sM&<!{7'D_S2=!#3L%!zQ5ZO1S2>O1S2?O1S2@O1S2A!tr%BO2S2CO1S2DO3O2!s$1!tH,:!u#-!st$E!tP&F!tw8;!uV1tO1S2GO1S2H!s]&I!w~,!}3&!u-,!sP%J!tn%KO2S2LO1S2M!t//<!t/,!uO%N!t#&O!y#-Q2L!x~%2P!x~%2QO1S2R!wS$g00E<S2Sg00EXS2Tf9O2S2UQ2Sf9!~5F;O1S2V!tr%W!xa,X!s,%YO1S2!vF$[!vf%Ig00F6S2\Q!t8']!t8&bQ!#3g%!sx$^O2S2_!sZ$!sR$g00FRS2`g00GmS2af<!t8$!sD$1`Q2`Q2af=O1O1f<O2g00IES2b!#:M$JWS2cQ2ap,2ds!tf%dO2S2e!t_$!t-+L0S2fQ2af>!sJ%gO2Q2SQ2gQ!tW&!sR$f>g00MLS2hQ2af?!sQ%i!sQ&i!u=-:O1S2jO2S2k!sd,!t8%NiS2lQ2af@!se%m!se&m!t8&g00PFS2nQ1>!s%$Ig00P`S2og00QhS2pp,3RNGg00S<S2qp,2fxfE!xx$<!wy-1!#4n,2!s27!s5%WO1S2r!tX%sO1!s$;S2t!yq&ufCg00T=S2vO5Q!tN'0!tN:!#8:4!{C%!t9@w!t9&xg00UPS2y!#>e'g00VfS2zfCQ2Mg00WhS2{g00XeS2|Q!s%7g00YDS2}!t$%~O1S30O1S31O1S32O1S33O1S34O1S35f@O2O3fBfAO5Q2vO5O4!wF%YcS36!#?O$!#?i-0O4S37g00[7S38fEf0!#38$i201RpB0120O2!#B,$!s+Yf0!#3T/RO2Q!#?R3<Q!#?+&8!#9v3<Q!#>^&!sB8_O2Q!#;H3<Q!#:p><Q!#:J$x!s>5{O2Q!#9]3<Q2!}}$8!s>5;!th0!s?-<O2Q!#7/8!sg-=!um+9!ts4=!um+!sB8!um8=!um@=!um:=!um:=!um:=!um+9!um1=!um;!sI,>Q!#9^&!sb2?Q2IO2Q!#8j0@Q2OO2Q!#86%Q2SQ2Tf=O2S39Q2Sf=Q!#7;'!#4H$f=O2!s?&!#6x,!#6Z%@!}Q$!#6n0AO1O1f@O2Q!#6J/Q!#6E$B!}#$3:!#53$3:!#6E0BQ!#6@$C!sL%;!sL&;Q!#6,1Q!#6$$D!sM%<!sM&<!tq+!#5{+Q2oQ!#5q&!#4D'IQ2ufGQ!#4X12xQ!#3Y,Q2zfGQ2MQ2{Q35fD!~`$FfE!~`/Q37Q38fI!~>'!~9s?!{2+;!z84@!{2+<!sB7!{28@!{2@@!{2:@!{2:@!{2:@!{2+<!zN1@!{2=!se-A!uO+=!tq4A!uO:A!uO@A!uO:A!uO:A!uO:A!uO+=!uO1A!uO9!sG,B!}Y+!s`2C!}Y7D!}Y7A!}=%A!}V4!s?,!}V5D!}V6E!}V$D!}V:F!|a%!~S%Q3=!}V1F!}V&G!sL%>!sL&>!}V:H!sM%?!sM&?!}VKMQ2ufK!}VEK!}V,H!}V$JfI!}V6M!}V{C!zi+?!z34D!zi:D!zi@D!zi:D!zi:D!zi:D!zi+@!z/1D!zi;!sc-E!u1:E!u1@E!u1:E!u1:E!u1:E!u1+A!u11E!u17!sE,F!|r+!s^2G!|r$S3@!|u2H!|u7E!|\%E!|u4!s?,!|u5H!|u6I!|u$H!|u:!#N~$3!}r%Q3A!|u1J!|u&K!sL%B!sL&B!|u:L!sM%C!sM&C!|uKQQ2ufO!|uEO!|u,L!|u$NfM!|u6Q!|u{G!zN$S3D!zQ5H!zQ@H!zQ:H!zQ:H!zQ:H!zQ+D!yq1H!zQ9!sa-I!to@I!to:I!to:I!to:I!to+E!to1I!to5!sC,J!|@+!s\2K!#:46L!|=7!sM$SfI!|=4!s?,!|=5L!|=6M!|=$L!|=:N!{H%!}:%Q3E!|=1N!|=&O!sL%F!sL&F!|=:P!sM%G!sM&G!|=KUQ2ufS!|=ES!|=,P!|=$RfQ!|=6U!|={K!z1@L!z1:L!z1:L!z1:L!z1+H!yS1L!z17!s_-M!tO:M!tO:M!tO:M!tO+I!tO1M!tO3!sA,N!{X+!sZ2O!{X7P!{X7M!{?%M!{X4MO2S3H!sB&!{[5P!{[6Q!{[$P!{[:R!zf%!|X%Q3I!{[1R!{[&S!sL%J!sL&J!{[:T!sM%K!sM&K!{[KYQ2ufW!{[EW!{[,T!{[$VfU!{[6Y!{[{O!yl:P!yl:P!yl:P!yl+L!y81P!yl5!s]-Q!t5:Q!t5:Q!t5+M!t51Q!t51!s?,R!zy+!sX2S!zy7T!zy7Q!zy%Q!zy4!s?,!zv5T!zv6U!zv$T!zv:!#fv$3L!z%&L!zv1V!zv&W!sL%!|]%Q3M!zv:!#gY$3N!sM&N!zvK]Q2uf[!zvE[!zv,X!zv$ZfY!zv6]!zv{S!yO:T!yO:T!yO+P!xu1T!yO3!s[-U!ss:U!ss+Q!ss1U!ss/!s=,V!zB+!sV2W!zB7X!zB7U!z%%U!zB4!s?,!zB5X!zB6Y!zB$X!zB:Z!yM%O!yM&O!zB1Z!zB&[!sL%P!sL&P!zB:\!sM%!|4%Q3Q!zBKaQ2uf_!zBE_!zB,\!zB$^f]!zB6a!zB{W!y5:X!y5+T!x]1X!y51!sY-Y!sY+U!sY1Y!sY,!s;,Z!yf+!sT2[!yf7\!yf7Y!yM%Y!yf4!s?,!yf5\!yf6]!yf$\!yf:^!xq%R!xq&R!yf1^!yf&_!sL%S!sL&S!yf:`!sM%T!sM&T!yfKeQ2ufc!yfEc!yf,`!yf$bfa!yf6e!yf{[!xs+W!xE1\!xs7]!xs+X!sT1^!xs7_!xs7!w|$Sf\!xs4!s?,!xs5_!xs6!w`$f_!xs:a!w~%!#4X$Q3U!xs1a!xs&b!sL%V!sL&V!xs:c!sM%W!sM&W!ss&faQ!$5\G!$4}%ffefdO<!#t<$\8S3XQ2!$$s71!s+1!#w%1uO!#vg-3Y!s,%Z!s</!s9%[!t&:1Q!sT7\!tX=!s/$!t7%!s^5]g00]9S3^!us=O6S3_!v@1g00^JS3`g00^gS3!#}p&!tR$7O1S3bO2S3cfffeO;!vP%`FS3d!w4Mgffg00aWS3efeO1g00c1S3f!s2&dIS3gfeO1Q2afeO1O?!#5q&Cg00eaS3h!sD$3h!$#Z&3!sG/g;S3i!sG%i!sG-JQ1CQ3!sw$Q!uJ+!#EZ'!#39BjQ2ufh!#39Dh!#39+eO2O3fgff!#395j!#392f0Q!z1%3[Q3\Q3]Q!w\3Q3cfhfg!w8$Q!w3OjfiQ3efhO1Q3f!s,%g!s,$2afh!v|0Q3h!sF%!vw6Q3i!sB%!vr7h!vr8!tvRkfjQ3efi!tv%!s,$g!s,$2afi!tv4i!tv>i!tv;i!tv5!xhDnQ2ufl!xhEl!xh,i!xh$kfj!xh6n!xh7!vDNmflQ3efk!vD%!s,$g!s,$2afk!vD4l!vD>l!vD;l!vD6!s{/m!s{>m!s{;m!s{3!w?DrQ2ufp!w?Ep!w?,m!w?$ofn!w?6r!w?6!uI+o!uI>p!uI;p!uI4!s]/q!s];q!s]1!u~DvQ2uft!u~Et!u~,q!u~$sfr!u~6v!u~=ifs!u';t!u'1g00hXS3j!#4`Cvfuf=!#<F&i]S3k!sY/fv!sR'fuO8!sK%jhS3lQ2p!sB%fu!$2A&l2S3mfuO1!s5%mIS3n!sM'p!sM,nRS3o!tY+fv!x;$g00oYS3!sz&g010]S3q!xV%3pfvg011eS3rp!$=z$3cO3Q1=g0132S3s!u|$A!sw&0O1g013KS3tQ1@O1S3uO3O1S3vQ!sP'fxf1O1Q!s?%!#C\$i211xpB1121!wC%!s$'!tP$!v21w!v2+v!v2$Q!v,%!s=$fv!x9&mfv!v$$Q!u{%w!sV&!sC%!uv-w!u[+!sf$Q!ul-wQ!ug3Q!u;/y!u;4!u65!zzD{Q2ufy!zzEy!zz,v!zz$xfw!zz6{!#6;6!v\1y!v\+x!v\/z!v\$y!v\+y!v\/z!sV$y!v\5z!vK+z!v\3z!v\A|!v\G!tl+{!tl$z!tl+z!tl/{!tl$z!tl5{!t[+{!tl3{!tlA}!tlD!xHCp+01@Q2uf}!xKE}!xK,z!xK$|f{!xK5!sx$!xN7!v@$}!v@$|!v@+}!v@/~!v@$}!v@5~!v/+~!v@3~!v@@p+01A!vCE!tZ%~!tZ-!u<$!t]$~!t]4!sB$!tO'!sO'!tc/!vs%!tfCB!tfB!x%GDQ2u!sr$!x+D!sL&!x/'~O2O3!v<$!uD%!x58D!x57!uu$A!vI2C!t9$+01B!vL8C!v8/C!vL6C!vLDE!vLC!t]/D!t]'C!t]8D!tI/D!t]6D!t]DF!t]@!x%GH!x%&F!x%HF!x%+!uM%!x+&E!uE%!x+8H!x+7!v@'F!v@'E!v@8G!v+/G!v@6G!v@DI!v@A!tB5H!t-/H!tB6H!tBDJ!tB>!wZGL!wZ&J!wZHJ!wZ0G!wZ'I!uC%!wZ8L!wZ7!u}1J!ui/K!u}6K!u}DM!u}?!sn+L!t&6L!t&DN!t&<!w#GP!w#&N!w#HN!w#0K!w#'M!tx$!w#9P!w#7!uQ$N!ue6O!ueDQ!ue=!sl+P!slDR!sl:!vQGT!vQ&R!vQHR!vQ0O!vQ'Q!tv$!vQ9T!vQ<R!uODU!uO:fV!#RkN!sp$!ub%3ep+01SO1Q3f!s0+g!s0'2a!s0&O?Q1Ig013mS3w!#5%%Ug0150S3xp!$`p+3O1Q2|Q2}O1Q2bQ1C!t/&TO1O2g0168S3y!s=2O7!v=$!s}/7JS3z!s}'cQ2~!ss'f!s\+Q!sn&f!sn?8PS3{!sn7g!sn4g!sn1g019VS3|!ss'!$cO'!vo&1S!v;&TO1O6!sW%:aS3}!sW'!y;&!sJ+4!sJ%;jS3~!sG83!sG%=FS40!x8PV!to%!sp,<g01>[S41!sT$!w1,!vK,!ue,!s]-5O!#C#'!#3cHY!|8&W!|8HW!|80T!|8'!u4%!|89Y!|87!xN'WQ!z8HV!xS/!s8,!yC2XQ!z->W!z-4W!si9!z%=W!z%4!si/!y|'X!y|<W!y|&Q!yw+X!yV/W!yw&Q!yr%!sB43Q1IQ!ymRY!t`%!sk,<Q!yh1W!yh+W!yh+W!yh+W!yh4!vK/Y!w6?X!w64X!w66Y!w6?X!w64X!w66Y!w6<X!w64Y!vr/X!w61!sB4!w6WZ!t`%!sk,!w63X!w6+X!w6+X!w6+X!w61!}vG]!}v&[!}vH[!}v0X!}v'!u,%!}v9]!}v?[!xq?Z!xq4Z!xq6\!xq?[!xq4[!xq6\!xq<[!xq4\!xU/[!xq1!sB4!xqW]!t`%!sk,!xq3[!xq+[!xq+[!xq+[!xq2!vI/]!vI?\!vI4\!vI6]!vI<\!vI4]!v,/\!vI1!sB4!vIW^!t`%!sk,!vI3\!vI+\!vI+\!vI+\!vI/!|:Ga!|:&_!|:H_!|:0\!|:'!u'%!|:9a!|:?_!x+?^!x+4^!x+6`!x+<_!x+4`!wh/_!x+1!sB4!x+W!sc$`!sk-!x+3_!x++_!x++_!x++_!x+0!u\/a!u\<`!u\4a!u@/`!u\1!sB4!u\Wb!t`%!sk,!u\3`!u\+`!u\+`!u\+`!u\,!z`Ge!z`&c!z`Hc!z`0`!z`'!u%%!z`9e!z`7!w?'c!w?<b!w?4d!v{/c!w?1!sB4!w?W!v{$d!sk-!w?3c!w?+c!w?+c!w?+c!w?-!u-/e!tj/d!u-1!sB4!u-W!t`$e!sk-!u-3d!u-+d!u-+d!u-+d!u-'!yEGi!yE&g!yEHg!yE0d!yE'!u#%!yE9i!yE7!vi'g!vM/f!vi1h!sB/g!viZi!sp$!sk-!vi3g!vi+g!vi+g!vi+g!vi+!te+i!te/h!teZj!sp$!sk-!te3h!te+h!te+h!te+h!te%!xNGm!xN&k!xNHk!xN0h!xN'!t}%!xN9m!xN7!vH$k!vH/j!vHZmp+01l!sk&k!vH6k!vH+k!vH+k!vH+k!vH&!tGUn!tL$!sm&l!tG6l!tG+l!tG+l!tG+lO1O5!wgF21!wg&o!wgHo!wg0l!wg'!t{%!wg821!wg6!v&Q20!tI&!uP$n!v&$1Ig01?mS42!sG$O1Q1I!sz&!s6+Q3og01ADS43!t1@!t#&oO1O!u$%!si%!#ag+20Q!%@F'EO2S44Q1E!#^W622!#it@!x00!tt$!x0$!s0%g!s0'!t]$20!x0K5!x0%23!x0G23!x0/20!x0&2!ve$1!x095!x03!uP%f0Q!wD%2!wD23!wD'Q!w?H22!w?'4!sd%!w?-3Q!w2=5!#n$B!t`,4!t`R3!t`'!vC$4!t`/4!t`>6!#kG>!xj14!xj+4!xj+4!xj+4!xjK9!xj&7!xjH7!xj04!xj'6!u`$!xj99!xj;!v{,6!v{R6!v{'!s'$7!v{/7!v{>9!#oDB!tNK7!tN'9!tS$!tN/8!tN>:!#m%<!xI18!xI+8!xI+8!xI+8!xIK=!xI&;!xIH;!xI08!xI':!u^$!xI9=!~5<!viL9!vi';!t;$!vi/;!vi>=!#plD2<!sf>>!#pf:!wO1<!wO+<!wO+<!wO+<!wOKA!wO&?!wOH?!wO0<!wO'>!un$!wO9A!wO=!v%$>!v%>A!v%I?!v%+?!v%+?!v%+?O1O5g01BV!#=,B!%H+'ra!#=:-,2HHO<Q1I!ve$\Q1E!sD$O2Q2\!sN&!%N9'iO1S45O2S46O2S47O2S48!sa,2Tp,1SO2S49!$VQ$p,!%X,2!$T/,23!$RT34:O2S4;Q!t,%<O2S4=!t,'SQ2T!#kv'O!$WZ&!#l/'3`Q1c!$D7,2S4>O2!sp$O2S4?!tt/!#am'!sm,!#a~&!s[0@!s[1{!s[3{!tJ1i!tJ-A!sm-B!sm1r!sm3!#wW,!s[,C!s[0!%d?'2S4D!s^&!%W~4!s%&g!vj%EO1S4!%:&$4GO2S4H!vv&IO2S4J!t-/g01D1S4K!yE$!t4%L!t4&!s;+Q1`g01E7S4Mg01EWS4NQ1Cg01F7S4OQ!%U\,O2S4PO1S4Q!$[U$!s?+S4RO2S4!y8$T!t[&UO2S4V!tX/GRS4W!tX-XQ2S!tX$!s;'Q2eO2S4Y!sh&ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4b!#IB%8Q4b!#3BFF!#3B%D!#3BGD!#3B/A!#3B&Cp+02B!#3B8F!#H+6!tl$1IQ4=Q4a!tuGJ!tu&H!tuHH!tu0E!tu'G!t^$!tu9J!tu7!tl$1IQ4?Q4`!tuGN!tu&L!tuHL!tu0I!tu'K!t^$!tu9N!tu7!tl$1IQ4@Q4_!tuGR!tu&P!tuHP!tu0M!tu'O!t^$!tu9R!tu7!tl$1IQ4BQ4^!tuGV!tu&T!tuHT!tu0Q!tu'S!t^$!tu9V!tu7!tl$1IQ4CQ4]!tuGZ!tu&X!tuHX!tu0U!tu'W!t^$!tu9Z!tu7!tl$1IQ4JQ4\!tuG^!tu&\!tuH\!tu0Y!tu'[!t^$!tu9^!tu7!tl$1IQ4VQ4[!tuGb!tu&`!tuH`!tu0]!tu'_!t^$!tu9b!tu7VQ4[g01HW!#?Fc!#:i%F!#;@%FQ1EO2O2g01Ik!t'i!sN'O2S4cQ2\!s6'Q1M!%x3$4dO2S4e!tC$KC!tC]A!tC'g01LYQ44!#Ae71!%qv$4fO1S4gO2S4!th$i!tM$Ml!tMU!%mK:!$o$$8O1S4jO1S4!%wP3S4l!u0,S4m!#Yz$OHS4n!#Xm'4lO2S4o!s-&p!zY$np!$Yk$PYS4qO2S4r!s=%!#BV+4>O2S4s!s='!#A~-S4t!s='!#A`&4AO2S4u!s='!#A0-S4v!s=&!%{t+1Q]S4wO2S4xQ4n!#?r,!#?&$yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51!sz$pQ50!|pGj!|p&h!|pHh!|p0e!|p'gp+02f!|p9!$mS6!tl%1IQ4rQ4~!tuGn!tu&l!tuHl!tu0i!tu'k!t^$!tu9!$i`6!tl%1IQ4sQ4}!tuF32!tu%30!tuG30!tu0m!tu'o!t^$!tu832!tu7!tl$1IQ4tQ4|!tuG6!tu&4!tuH4!tu/31!tu&3!s'$2!tu96!tu7!tl$1IQ4uQ4{!tuG:!tu&8!tuH8!tu05!tu'7!t^$!tu9:!tu7!tl$1IQ4vQ4z!tuG>!tu&<!tuH<!tu09!tu';!t^$!tu9>!tu7!tl$1IQ4xQ4y!tuGB!tu&@!tuH@!tu0=!tu'?!t^$!tu9B!tu7xQ4y!sh$Q!&6b<!#7P$+03B!$ju%1ReS52p+03CO!$j`$1T<S53Q2p!s;$p,1SQ4q!tN%!s=,!#7I/!sB4z!sB>!#7S,!sB4!#7X,!sB3!#QF'4w!sB%1CQ1CQ2\!#7^+f1O2S54!#Pi$f2!s5%5Q4TO2S56!%-H%2O2S57g01UIS58!t,&Hf4f3O4!#Xu$S59!#X~'000i224len'pB1122i232P!s2%3!vL%VUS5:!tu+!#l|'FO2S5;Q2=!w9%O2S5<!u/$g01WeS5=!w9,!uA-W!uA0>Q2\Q55Q4YO2S5?Q!tg1!t_%!tY/YAS5@!we53!vi$@!w&5!s?0!#;E/3!#X`%2eO2S5A!sK&D!#S+03!tV%!zG%!s$7!|9GG!|9&E!|9HE!|90B!|9'D!vk%!|98G!|96!{W%E!wD%!y{+F!{R9F!{R>F!{R>F!{R>F!{R>F!{R;54Q56Q57Q!zv+K!zv1B!y5>Q!zc+FQ5;Q!zK&Q!zF%F!zF/5>Q5?Q!ssB@!v85!s?1!y}9F!y}3!yr+G!yrS!vQ/G!x$9G!x$>G!x$>G!x$>G!x$>G!x$ML!x$1C!x$HG!x$5G!x$6C!x$EG!x$;G!x$;G!x$<H!x$P!~rGK!~r&I!~rHI!~r0F!~r'H!v=%!~r8K!~r7!x4'I!yc9J!yc>J!yc>J!yc>J!yc>J!ycMO!yc1D!ycHJ!yc5J!yc6D!ycEJ!yc;J!yc;J!yc<K!ycQ!vO/K!wg>K!wg>K!wg>K!wg>K!wgMP!wg1E!wgHK!wg5K!wg6E!wgEK!wg;K!wg;K!wg<L!wgN!~JGO!~J&M!~JHM!~J0J!~J'L!v;%!~J8O!~J?M!yJ>N!yJ>N!yJ>N!yJ>N!yJMS!yJ1F!yJHN!yJ5N!yJ6F!yJEN!yJ;N!yJ;N!yJ<O!yJO!vM/O!wI>O!wI>O!wI>O!wIMT!wI1G!wIHO!wI5O!wI6G!wIEO!wI;O!wI;O!wI<P!wIL!}kGS!}k&Q!}kHQ!}k0N!}k'P!v9%!}k8S!}k?Q!y+>R!y+>R!y+>R!y+MW!y+1H!y+HR!y+5R!y+6H!y+ER!y+;R!y+;R!y+<S!y+M!vK/S!w'>S!w'>S!w'MX!w'1I!w'HS!w'5S!w'6I!w'ES!w';S!w';S!w'<T!w'J!}/GW!}/&U!}/HU!}/0R!}/'T!v7%!}/8W!}/?U!xf>V!xf>V!xfM[!xf1J!xfHV!xf5V!xf6J!xfEV!xf;V!xf;V!xf<W!xfK!vI/W!ve>W!veM\!ve1K!veHW!ve5W!ve6K!veEW!ve;W!ve;W!ve<X!veH!|KG[!|K&Y!|KHY!|K0V!|K'X!v5%!|K8[!|K?Y!xH>Z!xHM_!xH1L!xHHZ!xH5Z!xH6L!xHEZ!xH;Z!xH;Z!xH<[!xHI!vG/[!vGM`!vG1M!vGH[!vG5[!vG6M!vGE[!vG;[!vG;[!vG<\!vGF!{gG_!{g&]!{gH]!{g0Z!{g'\!v3%!{g8_!{g?]!x&Mc!x&1N!x&H^!x&5^!x&6N!x&E^!x&;^!x&;^!x&<_!x&Fg01ZU!~>'g01[og01\J!s8'!{j$g01]\!s83^j!s\-_og01aES5Og01aeS5Pg01big01cmQ1<g01dSO2O1g01e`S5QQ5PO1O3!vN$g01f!t}%!sF$gY!s2&!tn%fIO!$Y2$g01i1S5R!tD-j3S5SQ35g01kCS5TO5Q!sF,Q5T!sA%lSS5U!$c6&!sF+`Q!sa$Q!s\1`!s\%Q5UO!$M\F3d!{<&b!{<Hb!{<0_!{<'a!tH$!{<9d!{<7!t|'b!u:8c!u:-p!y6$!'-L:!t/$O5!v60eQ1`Q2CQ1MQ2?O1S5VO2S5WQ35!$K|,2@O1S5XO2S5Y!sf>JO1S5ZO2S5[!sf%Q1aQ5Y!&xg$5\!&xg$5]!sh=19O1S5^O2S5_!sh,!tV&2HO2S5`!st&a!st&b!st:!sT%c!v7$`!sJ;jO2S5d!yM%m_S5eQ2jg01ng!$I;15f!u&>2Q12Q2!u0$gO1S5h!sY%i!va-!uI%j!tU;!sD$k!sV/!wK$l!tCD0O1O1S5mO1S5nO2S5o!uB$20CS5pQ1Cg020cQ2=g021@!uG&Q4dO2S5q!$P0-Q!s5/n010!s#$20000S5r!tUDr!$6Y%5sO2S5t!yR1!$7?+[!$7+'2S5u!s|C12Q1!&NB$5v!s['w!vB/!t;$x!vr;KO2S5y!sV$!sx%j!sr%z!z~>A!t4%{!z{-u!z,&!'-d%5}!u,>8O1S5~O2S60!tF'gO1S61!ua@24!uT&62!tF-x!tF%63!tF%64!vMG!'3~$65!sw'6!wP;!$Vt$!'/i/O2S67!t3:4GO2S68!tm,67!tm&9!tm&:!wM;TO2S6;Q35Q!u}B5m!tT'<!t6$m!sT:5XO2S6=Q35Q27!x:>VO1S6>O2S6?!u|-!y,$6@!tXA!ve&AO2S6BQ35!$B&'!s\<!z`$2S6C!t9$}!wrF4jO1S6!&jp$1S6EO2S6F!yL'kO1S6G!#82-!si-4FO1S6HO2S6I!tk$1S!%Cb0!s$C!#;-F!%$_%3!%$_G3!%$_/3!%$_&3f!u0$!#;-8i!#;->gQ!#9w$!#9c3hQ!#9P$!#9:3hQ!#9#$!#8]3hQ!#8R9hQ5d!s?$f!s?5i!s?$j!s?5k!s?$l!s?5o!s?$r!s?5t!s?$u!s?5w!s?$x!s?5y!s?$z!s?5{!s?$!ys3hQ!#3t$!|m4hQ!#3W$!#3A3hQ!~w%!~M4hQ!~B%!~+4hQ!}y:hQ!}d:hQ!}Y:hQ!}F%!}:4hQ!|z?hQ!|j:hQ!|E%!|=1hQ!|&[!t&/i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+;i!z+@i!z+;i!z+8i!z+Y!#7-F!%3?%3!%3?G3!%3?/3!%3?&3j!ts$!#7-8m!#7->k!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g;l!{g@l!{g;l!{g8l!{gZ!t$/m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi;m!yi@m!yi;m!yi8m!yiW!#6PE4!%>$%3!%>$G3!%>$/3!%>$&3n!tq$!#6P741!#6P>o!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L:40!{L?40!{L:40!{L740!{LX!s~/1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN;1!yN@1!yN;1!yN81!yNU!#5rF!%Gj%4!%GjG4!%Gj/40!#5r%42!to$!#5r85!#5r=43!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1;4!{1@4!{1;4!{184!{1V!s|/5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3;5!y3@5!y3;5!y385!y3S!#5<F!%P<%4!%P<G4!%P</4!%P<&46!tm$!#5<89!#5<>7!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn;8!zn@8!zn;8!zn88!znT!sz/9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp;9!xp@9!xp;9!xp89!xpQ!#4^F!%XQ%4!%XQG4!%XQ/4!%XQ&4:!tk$!#4^8=!#4^>;!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS;<!zS@<!zS;<!zS8<!zSR!sx/=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU;=!xU@=!xU;=!xU8=!xUO!#4$F!%a&%4!%a&G4!%a&/4!%a&&4>!ti$!#4$8A!#4$>?!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8;@!z8@@!z8;@!z88@!z8P!sv/A!x:;A!x:;A!x:;A!x:;A!x:;A!x:;A!x:;A!x:;A!x:;A!x:;A!x:;A!x:;A!x:;A!x:@A!x:;A!x:8A!x:M!#3JFE!#3J%C!#3JGC!#3J/@!#3J&B!tg$!#3J8E!#3J>C!yu;D!yu;D!yu;D!yu;D!yu;D!yu;D!yu;D!yu;D!yu;D!yu;D!yu;D!yu;D!yu;D!yu@D!yu;D!yu8D!yuN!st/E!ww;E!ww;E!ww;E!ww;E!ww;E!ww;E!ww;E!ww;E!ww;E!ww;E!ww;E!ww;E!ww@E!ww;E!ww8E!wwK!~lGI!~l&G!~lHG!~l0D!~l'F!te$!~l9I!~l?G!yZ;H!yZ;H!yZ;H!yZ;H!yZ;H!yZ;H!yZ;H!yZ;H!yZ;H!yZ;H!yZ;H!yZ;H!yZ@H!yZ;H!yZ8H!yZL!sr/I!w\;I!w\;I!w\;I!w\;I!w\;I!w\;I!w\;I!w\;I!w\;I!w\;I!w\;I!w\@I!w\;I!w\8I!w\I!~6GM!~6&K!~6HK!~60H!~6'J!tc$!~69M!~6?K!y?;L!y?;L!y?;L!y?;L!y?;L!y?;L!y?;L!y?;L!y?;L!y?;L!y?;L!y?@L!y?;L!y?8L!y?J!sp/M!wA;M!wA;M!wA;M!wA;M!wA;M!wA;M!wA;M!wA;M!wA;M!wA;M!wA@M!wA;M!wA8M!wAG!}XGQ!}X&O!}XHO!}X0L!}X'N!ta$!}X9Q!}X?O!x|;P!x|;P!x|;P!x|;P!x|;P!x|;P!x|;P!x|;P!x|;P!x|;P!x|@P!x|;P!x|8P!x|H!sn/Q!v~;Q!v~;Q!v~;Q!v~;Q!v~;Q!v~;Q!v~;Q!v~;Q!v~;Q!v~@Q!v~;Q!v~8Q!v~E!|zGU!|z&S!|zHS!|z0P!|z'R!t_$!|z9U!|z?S!xa;T!xa;T!xa;T!xa;T!xa;T!xa;T!xa;T!xa;T!xa;T!xa@T!xa;T!xa8T!xaF!sl/U!vc;U!vc;U!vc;U!vc;U!vc;U!vc;U!vc;U!vc;U!vc@U!vc;U!vc8U!vcC!|DG!'3H%4!'3HG4!'3H/4!'3H&4V!t]$!|D9Y!|D?W!xF;X!xF;X!xF;X!xF;X!xF;X!xF;X!xF;X!xF;X!xF@X!xF;X!xF8X!xFD!sj/Y!vH;Y!vH;Y!vH;Y!vH;Y!vH;Y!vH;Y!vH;Y!vH@Y!vH;Y!vH8Y!vHA!{fG!'18%4!'18G4!'18/4!'18&4Z!t[$!{f9]!{f?[!x';\!x';\!x';\!x';\!x';\!x';\!x';\!x'@\!x';\!x'8\!x'B!sh/]!v,;]!v,;]!v,;]!v,;]!v,;]!v,;]!v,@]!v,;]!v,8]!v,?!{0G!'0-%4!'0-G4!'0-/4!'0-&4^!tY$!{09a!{0?_!wh;`!wh;`!wh;`!wh;`!wh;`!wh;`!wh@`!wh;`!wh8`!wh@!sf/a!uj;a!uj;a!uj;a!uj;a!uj;a!uj@a!uj;a!uj8a!uj=!zRG!'/x%4!'/xG4!'/x/4!'/x&4b!tW$!zR9e!zR?c!wM;d!wM;d!wM;d!wM;d!wM;d!wM@d!wM;d!wM8d!wM>!sd/e!uO;e!uO;e!uO;e!uO;e!uO@e!uO;e!uO8e!uO;!ytG!%-n%4!%-nG4!%-n/4!%-n&4f!tU$!yt9!%-n>4g!w2;!%&>:4!%&>:4!%&>:4!%&>?4!%&>:4!%&>74!%&>;!sb0!$}F:4!$}F:4!$}F:4!$}F?4!$}F:4!$}F74!$}F9!y>G!$|~%4!$|~G4!$|~/4!$|~&4j!tS$!y>9!$|~>4k!vo;!$xN:4!$xN:4!$xN?4!$xN:4!$xN74!$xN9!s`0!$sV:4!$sV:4!$sV?4!$sV:4!$sV74!$sV7!x`F5!$s6%4!$s6G4!$s6/4!$s6&4n!tQ$!x`85!$s6>4o!vT:5!$n^:5!$n^?5!$n^:5!$n^75!$n^7!s^0!$if:5!$if?5!$if:5!$if75!$if5!x&G!$iF%5!$iFG5!$iF/50!x&&52!tO$!x&9!$iF>53!v9;!$dn?5!$dn:5!$dn75!$dn5!s\0!$_v?5!$_v:5!$_v75!$_v3!wLG!$_V%5!$_VG5!$_V/5!$_V&56!tM$!wL9!$_V>57!uv@!$Z~:5!$Z~75!$Z~3!sZ0!$V%:5!$V%75!$V%1!viG!$Ua%5!$UaG5!$Ua/5!$Ua&5:!tK$!vi9!$Ua>5;!uV;!$Q+75!$Q+1!sX0!$L/75!$L//!v-G!$Kg%5!$KgG5!$Kg/5!$Kg&5>!tI$!v-9!$Kg>5?!u;8!$G2/g022dp!&WF%g0247p!&hyR!&h>'HO<O!+D{%g025KS6Jp,1SQ!%V1$KQ2TO3g025k!sp&3HWF!w=%2\Q1MQ2WO!+Hn-2Q2\!s5,!sG$Y!%ds$g027:!sk:13O!+FB-!+[u$!s5'!&kw%5^O2S6L!sq&8I!ui^Q33Q1Qg029`S6Mg02:<S6Ng02:gS6OQ33Q3!|I$!%WF$pO1S6P!v/&Qg02;?S6Rg02;dS6SQ1CQ6OQ4MQ2Sg02<CS6TQ33Q6Pg02<eS6U!sH$PO2S6VQ35Q5~Q!s:%!sw%WO<Q5Qg02=?S6XO1g02=kS6YQ!s3&>KS6ZQ1C!s3%iS6[!s3'?GS6\g02?kS6]!s;'@VS6^g02A5S6_Q6_g02AUS6`g02B5S6a!xU%B`S6b!tf,cg02CCS6dQ!s<%!th%eO4g02CjS6fO7g02DJQ!t6&Q6`O2S6gg02Dlf0f2Q6UQ5pg02E^S6hO2S6iQ1J!s9%F>f0f2O2Q6hO3dg02FjQ1CQ2Tf1O3O4S6ji244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q6Qf0i277__arith!s<$7O4i287liafas!sO%8O>Q3p!y7%g02GIS6k!%oo$g02GfS6lg02HBS6m!s<%O2S6nQ33g02HbQ4l!yk%2sp!yp1O6g02InS6o!%pd%2TQ2TO4S6pO4S6q!|=$JNS6r!sF&6q!%mR$=!{V'!&pM'2JkS6sQ1<f0O2S6tO2S6uQ2SQ6tQ4HO2O2S6vp+038f1f2f!#CZ%i292HxpB0129!s+$1Q1=Q6!'9r/5G!'9r0!sQ$1121g02KUS6w!|L_2}!'|5'1QQ6MQ6NQ6O!s=-!|J%2T!~9'O2S6xQ6RQ!|=1Q6T!s[$T!{w&!%_}$y!t',!~w&!sD%!sr-z!|B$!|0$Q!|8&Q!|3&Q!|-&Q6\!zl,^Q!{r$Q6`Q!{h$!{M&!t>%{Q!{^+!t1-|O4Q6fO7Q6gQ6j!zX%!zL%!zC'xf0!z8'!z,%!v'1!+#N&|Q35O1S6}!#3W+3O1Q1^O2S6~!v3:!uw3zQ6}Q1^!v$'^O2S70!u{d|!up-!sy$1!ukD~!uk3O@g02LlS72Q6lQ6nQ2}g02N3!|N?S73Q!|;$74!s['!ug&!s?+5O2Q!zcd33!z^333!zY+6PO2S76!zT@y!#7o$Q6V!w2d!y|%c!w#C76!yl@33Q!y_'6P!w{&7!u99!u0'!yP&!yEfcQ6dQ!y:E77!u93S78O@Q72Q!x^+33!xY,9!xYe!yT&!x^3!s=+!}11!xh%:!}1L!xrl|!xrJ:!xr4!v_+5Q79O2p+05E!+vBI!&t]&5Jp+05Ip+05!'0`%!+o;2!+t8;4lO6S7;!t61Q3c!s|,!+o`N!t_+K!sf$!'Ls$5IO!'Ls%!s0%g!s0'2a!s0&!+j\0!sO+!#EO'3!sE-i!sE+!+d^5!sB+!#EE'!+soIp+05!'@t%5!'@tG5!'@t/5!'@t&!uo&!#J98!'@t6!wo2!wP:L!t%$!wPXNp+05M!wP&L!wP+L!wP+L!wP+L!wP7L!wPAL!wP>LO!+tM_!u9+O!u>$!u9&M!u9+M!u9+M!u9+M!u97M!u9AM!u9>MO!+thSp+05!'E`%5!'E`G5!'E`/5!'E`&!um&!ya9!'E`6!vtRQ!tI%!vt%O!vt+O!vt+O!vt+O!vt7P!vtAP!vt>P!vt6!+o;1!{o:R!u0$f5!#5<%!+hR/!sF%!um'+05Q!+hX,!sC,!s?$!vl%m!s3%1!s3$n!sL-p!sL/o!t[,+05!,1/%3!sx,!+Q[05!+NDC5T!'j_?O!#dc,!uW5S!uW/R!uW2S!uW'R!uW/R!uW2!se-!uW7S!uC/S!uW6S!uWDU!uWF!|UG!&T~%5!&T~G5!&T~/5!&T~&5T!uK%!|U8!&T~6!w:5U!w:/T!w:2V!w:'U!w:/U!w:2V!se'U!w:8V!v~/V!w:6V!w:DX!w:Ff6!#3'RX!vD$!#3'%V!#3''V!#3''V!#3''V!#3'&!+9m&5X!&DW+1!+My<5!+LK/!s8,!+C305!+My>5!+My3!si;!+;M;5!+My35!+My55!+My;5!+My35!+M]-5!+My0!sB5!xZ$!'}5H!wc+Y!t`%!sk,!+$915!+My'5!+My'5!+My'5!+My4!}IF\!}I&Z!}IHZ!}I0W!}I'!u/%!}I9\!}I7!x0'Z!yhIY!yh4Y!x}6!+J`>5!+J`35Z!si9!yh=Z!yh4Z!yh6[!yh<Z!yh4[!yL/Z!yh1!sB4!yhW\!t`%!sk,!yh3Z!yh+Z!yh+Z!yh+ZO!+Tc=5\!w6?[!w64[!w66!+Np>5!+Np35!+Np55!+Np;5!+Np35!+NT-5!+Np0!sB5!w6W]!t`%!sk,!w63!+Np'5!+Np'5!+Np'5!+Np2!}vF`!}v&^!}vH^!}v0[!}v'!u,%!}v9`!}v?^!xq?]!xq4]!xq6!+L:>5!+L:35!+L:55_!xq<^!xq4_!xU/^!xq1!sB4!xqW`!t`%!sk,!xq3^!xq+^!xq+^!xq+^O!+Tc;5`!vI?_!vI4_!vI6!+O];5!+O]35!+OA-5!+O]0!sB5!vIW!sc$`!sk-!vI3!+O]'5!+O]'5!+O]'5!+O]0!|:F!&Y1%5!&Y1G5!&Y1/5!&Y1&!u'&!|:9d!|:?b!x+?a!x+4a!x+6!+Ml;5!+Ml35c!wh/b!x+1!sB4!x+Wd!t`%!sk,!x+3b!x++b!x++b!x++bO!+Tc95d!u\<c!u\4!+P--5!+PJ0!sB5!u\W!u@$d!sk-!u\3!+PJ'5!+PJ'5!+PJ'5!+PJ-!z`Fh!z`&f!z`Hf!z`0c!z`'!u%%!z`9h!z`7!w?'f!w?<e!w?4!+Np-5!+Np0!sB5!w?Wh!sp$!sk-!w?3f!w?+f!w?+f!w?+fO!+Tc75h!tj/g!u-1!sB4!u-Wi!sp$!sk-!u-3!+Px'5!+Px'5!+Px'5!+Px+!yEFl!yE&j!yEHj!yE0g!yE'!u#%!yE9l!yE7!vi'j!vM/i!vi1!+OZ-5j!viZl!sp$!sk-!vi3j!vi+j!vi+j!vi+jO!+Tc25l!te/k!teZm!sp$!sk-!te3!+QA'5!+QA'5!+QA'5!+QA&!xNE60!xN&n!xNHn!xN0k!xN'!t}%!xN860!xN7!vH$n!vH/m!vHY60p+05!+P>%5n!vH6n!vH+n!vH+n!vH+nO!+TcQ!tG+1!v\&!sm$o!tG6o!tG+o!tG+o!tG+o!+?yI64!wg%62!wgG62!wg0o!wg&!t{&!wg94!wg6!v&R3!tI&a!t:$!v&562!v&'!s0%g!s0'!sX%2O1O5f0!sZ23!sZ+3!sZ+3!sZ+3O!$W,%!#gK$!#Ty,64O1O2!&y^'!sF0f!sF,!#hV7!#Af,!sM'i!sM2g02OFS7<Q!-iA$!sO&1Q2d!so/1`Q4MQ4NQ1CQ!+;4$!sO'O2O1S7=!+;1%!s<'S7>O2!&{/$1!+%p&!s9$2\Q4QQ7=O!#H~'!~6I!$FN%6!$FNG6!$FN/6!$FN&66p+06!$FN86!$FN6!wR56!wRB7!wRI7!wR9Q!wM/7!wMK7!wM,?!wM,!s<$S7@!wM5@!wM,?!wM0!uH88!uHI8!uHF8!uHK8!uH,A!uH,!/+x$7B!uH5B!uH,A!ymQ!$IR%6!$IRG6!$IR/6!$IR&6:p+06!$IR86=!ymC!w'$:!w'I;!w'F;!w'K;!w',C!w',!s<$S7D!w'5D!w',C!yK>!tw$<!twF<!twK<!tw,E!tw,!s<$S7F!tw5F!tw,E!xzO!$LF%6!$LFG6!$LF/6!$LF&6>!xc$!xz9A!xzC!vZ$>!vZF?!vZK?!vZ,G!vZ,!-yT$7H!vZ5H!vZ,G!xQ2!tN/@!tNK@!tN,I!tN,!-z=$7J!tN5J!tN,I!x$M!%ie%6!%ieG6!%ie/6!%ie&6B!wi$!x$9E!x$9!v1/B!v1KC!v1,K!v1,!-nm$7L!v15L!v1,K!}&3!t/8D!t/,M!t/,!-oO$7N!t/5N!t/,M!w8K!%b1%6!%b1G6!%b1/6!%b1&6F!vy$!w89I!|:<!uj8F!uj'!ug,!s9&!ud2!sE+G!sE&!up%!sx5!sF&!s&$2!sf6H!sfBH!sf,!voG!%Zj%6!%ZjG6!%Zj/6!%Zj&6J!vX$!vo9!%Zj6!uI2J!uIBK!uI,g02PT!s}$!#Gs'+06Lfg!$Z3,6M!''G'TO2S7OQ35!#X}'O5g02Qgp+06N!si/Mfh!si/N!'2W'ZO2Q31g02S:!sN$!si&T!sP'O!#Z$:6NO1fXO7!s{,OQ!+\,-!tk%P!tk$!+Y\/`!sf,!um$5g02U]!sj&P!t=<OO1fY!t=/P!t=05^O2S7QQ35!-8a$!sY&!uE&Vi!s[&Q!t-<PO1fZ!t-/Q!uE1HO2S7R!uE'!'Dc+!x=4P!{H-5g02X5!sw&R!tJ<QO1f[!tJ/R!tJ1jO2S7SQ3!}=-Q!uR+YB!s[&S!t-<RO1f\!t-/!/9x05VO2S7T!vZ$l!sY,!t-&ZO!s[&T!t-<SO1f]!t-/T!t-06HO2Q!$a|,[X!sM&!,V{;6TO1f^!sx/UQ2L!'<~$\a!sJ,!tq&^:S7UQ1CQ7OQ1CQ1JQ1?Q6Y!,|}$7VO1S7Wg02^VS7!tI'WQ1Sf0O1Q35O4g02_VS7YQ7V!~]%!|^,2O2S7ZO3i2:1z!~B$:f8p,1Sg02`8S7[!uL$1O6Q1JQ7WQ!t/+V!-`u'!t1$Q7ZO3Q!tt&P!tt&!sV/X!t_/Q!tZ0!|M8W!y}&2O2O3!tg&7!w:,7!#~<+O1S7\!to5WQ1U!t;KV!t;/Q4mQ!+LpP6!%D=%6!%D=G6!%D=/6!%D=&6Zp+06!%D=86!%D=6!+LpS6!%>&%6!%>&G6!%>&/6!%>&&6^!t^$!tu9!%>&6!+LpS6!%8M%6!%8MG6!%8M/6!%8M&6b!t^$!tu9!%8M6!+LpS6!%3N%6!%3NG6!%3N/6!%3N&6f!t^$!tu9!%3N6!+LpS6!%/,%6!%/,G6!%/,/6!%/,&6j!t^$!tu9!%/,6!+LpS7!%'B%6!%'BG6!%'B/6!%'B&6n!t^$!tu87!,6T7!+LpR7!%$5%7!%$5G7!%$5/70!tu&72!t^$!tu9!%$56!tl$g02`Y!s{%!$Z-$1C!$Y02g02b4S7]Q1Cf1O2S7^Q!$o?+bRS7_!$Y?6g02c6S7`!$Y[8!$_fCg02cZS7!s7$13O2S7b!$Z&%S7c!sfA7b!$dZ+2[O2!s^+dO7Q3tQ6_O1Q!tgYg02d=S7eQ!t\-f!t\Fg02ddS7gQ!$iF'1cO2S7hQ10Q1:O1O3S7i!sy+jO7S7kO8!$\e:i2;4__x1!x;$;!su$!-V9&0O2S7lQ2Sf0!us$S7m!#JP,!x-%nQ2Sf1Q2kO2S7oO2!$E5,;f0!yE$p!#I@$!$]q$i2<;!$qc%_de!$rG$<O2!#Lq&aQ6JQ3`!zX&kO2Q2_O2!s0$!s:$O3g02eGS7pg02ehS7qg02g0S7r!#<B$76g02h6S7sp+078g02i:S7t!zH$OQ!---%!s0$Q2!s9+!$bB$!s=&!#Br+!sC$+074!s@'!#=/67!'QU&7u!s~'f!s@/S7v!se-!#F3<!sn,wO1S7xO2S7y!sx'h!sx1z!s>'l!s>1{!u&,3Q5Q!y\$O3!s$7g02iWS7|!s0$j^S7}g02kaS7~O4S80O3S81g02leS82g02mmS83g02o5S84g030=S85Q2|!s%o6}O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8Pg031ES8QQ2!sJ$RO2S8SQ1dO2S8TQ1m!t~$}O1Q8QQ2TO1O4S8UQ5OQ7qg032MS8VQ6hg033U!sI'!sQ/W!sQ+4GS8Xg035OS8YQ85Q!tY%ZQ6>Q5sO3S8[Q8YQ8PQ2TQ5nO3S8\O2S8]!sh%Q82Q8ZQ6AQ35!sd$!u:$^O4S8_!sH1E!sH$QQ6!v#$`O4S8a!sH'X!t1$3Q8P!uY&bQ1mQ1!+oK$!/f8$8cO3S8dQ!tL%e!t&-b!v,:f!sJ'W!sS-!u=$!ty%!x`%!w6%gO1S8hO1S8iO4S8j!tg44Q8PQ8QQ!$=W%!tt%kQ1mQ!tg%l!tg&m!t:-k!tg:n!v71>!t^$4!v\$!xz$oQ!x^%pO4S8q!u<95^!u<,!u/%rO1S8sO4S8t!u44o!u#&u!u#,v!u#&w!s}-u!u#:x!sJ'Vg036US8yg0375!yo7z!tJ1o!yL$~O3S8{!t?&|!t?-o!wT'PO4S8}!w<<2H!w<-~!u;+90!sz%91!sz-~!u;992!sJ'z!x}1H!vg-rO1S93O1S94O4S95!t_=j!t_,96!t_,7!t_&8!t2,!sE%!t_69!t_:jQ31!t_&!tZ%:O1S9;O4S9<!t_<5VO1O2S9=!tb&>!tb,?!tb&@!tb->!tb:A!tb95V!vC,!t]%BO1S9CO4S9DQ5QQ7qO1O3S9EO3S9FO3S9GO3S9HO3S9IO3S9JO3S9KO3S9LO3S9MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9SO3S9TO3S9UO3S9VO3S9WO3S9XO3S9YO3S9ZO3S9[O3S9\O3S9]O3S9^O3S9_O3S9`O3S9aO3S9bg037gS9c!#=0&!#<I+4GQ2Lp+03I!#DW$p-0Q!#DZ4Q!#DK+Q!#DF8!#BX:7fg039<S9d!sE7f3O6S9eO7S9f!#CJ+f!#AY<!#AQ$i2=4__p!#A_$=S9g!u+&!#AF'0O2S9hf!x{$iQ7n!#AA-!s+$=S9jf0Q4I!#Yk++04LO3!#AQ$!#AB$S9k!#Gd%!%#_fbQ1!'ig%9l!$yvB!%%V$4GO2!$y~&!$y|$S9m!wm+!wp[g039`S9n!x4O9e!uY@g03:DS9oQ!#G?$9lO3S9pQ7e!#G<&mO2S9q!ul&O7!t5<!y;94O6S9r!w'A!t=%!#HY$!#HN$4f!}D%s!tE+!#JF,!srR65!sr%t!sr'!z_B!zW%i2>4__p!#N[$>!wy+g03:gS9uQ1If1Q!+q^$0!y0&v!vJ$O2Q1If2Q2\Q9vQ4h!#OJ$!sQ&1!sQ&w!,/++!tm$2S9x!#Ik0!{P%!s+$>!#kP$1!,-\:!s%;1!s%Q!/uQ$!s$_S9y!#bN,Q4D!}W/3h!%&m%!}W+z!#R=;!{o0!#O|U7bQ7eQ!{:+!#Q-%KO2S9{O3S9!%9T&S9}!ydB|Q6dQ9p!{d,!yQ@!#4v'f0!y/%!tB%~O2S:0Q2SQ9~Q9v!#UJ$!#O@$!#cb-:1!v>/O:Q2nQ7VQ7VQ!#|O%!#cz+77!/{j$g03;AS:2Q!#Ng$9Q!#Nba5Q!#Nb>6!xU$2S:3Q!#Nb1!s@$S:!#OI-!#Nb=!sn&!sr%!tA'!#N\'!sr&6Q!#N\1!s>&7!t|,4!#N\@Q7|O3Q7}Q7~O4S:8Q8TO2!}Z%!$iJ'!#g[&f0O2S:9O!%NI'3<ES::f0O1Q:2Q:8!#?J'2O3S:;O2i2?2bs!xf$?O2eQ!#SA+Q80Q8UO4eQ7pQ7qQ81Q8WQ9aQ6y!#TN%:2!sJ$!sx'S:<Q:<O3eS:=!sn3WO4eS:>!sq-]Q9`g03=BS:?!x401CQ9uQ2\Q5tf0!#3y&!xS-nO2S:@Q6?!#\c':!}8,!#\R63=`S:AQ1CQ!#\X$2O2S:Bf!#<1'O4S:C!#?BB!#:K9!},Ao!wJ%>>S:DQ!}{/4lO2S:EO3S:FQ!s-%GQ7eQ!#]+%!07Z%2S:H!#=='!t7DQ:H!#;=$:IQ7eQ:F!~L,!#9i&!u;\Q!u622B!yW%J!%OQ&s!s6%K!tH$!u'R!si&!xF$LO3S:M!#5M+!t0+6>!t0%N!#<9+!#C$C@4__x!y9%@!vv$!yp'1`Q2=f0!wM&O!s-&Pf!#~T%9wQ:OO2O2!sU01!ul$S:Q!+0l$:Rf!#;W+2!u5&SQ1`Q:Q!t|$S:T!#5y%!#;T0@!#6,,p,!+9p$1a!#C}0Q7PQ7\O6!tO,!|z&ZO2S:U!tP$!s<-PO2S:V!#}y$:W!|B+:V!te&X!s4$U!vc%2!~E6]!~E1_Q9_g03>aS:Y!sN+!%c1/!s-++01oQ!}x$!#7<'1!#x@$!s7+f0!#ug&!#;pG!#;YAg03?oS:Z!#dW+!xuAS:[!t`+f0!tZ%1!s>$\f0!%eP'!#:R/Q6J!uC,bQ1cQ3`Q5~Q4M!%ND$:]O2S:^O2S:_O2g03@VS:`!sY+:_!#>PH!#L3Q!#>jF!#3d%d!#hi+:a!#hiD!#h7G!#Ec,<O3S:!#hu':cO7S:d!}EC!wK$IQ9h!#?>$4dO2S:!/>9%!#g^'_O2O2S:f!#g^1!z',4E!#ga&!#?E%3O6O8!#?IE!#;E&!|O$gQ6AO2!#}r&!#;v+Q!#;q0^O2O3!#9Z%!#;c6_!|D1aQ9^Q!|?/!%eW%Q6Gp+01g!|5%Q6G!zN+Q6G!|'4!%W8e6GO2S:hQ:ZQ:h!#ONB!tW'Q6GO3!#OQ0Q6JQ6GQ:_O2Q:`!s1%!ttJ!#qTY7e!u$/!sS?:hQ6dQ!zD+!uW?!$:2&6!/hV%6!/hV&!ud1!yaNgQ6E!yVF`!yVBa!yV1eQ9]Q!#AC:1`Q1fQ8cO2S:i!#AN&:@Q1n!#A=+g03A9S:j!#Ac,~O2S:k!%7e&CQ5~Q2TO3S:lO1S:m!#pw&!t=+`!#5A%!-Ev,!sk&nO2Q6J!s<3!$\Y$!+Uu$:pg03AZS:q!sL3r!#VL%!s4%s!wY,:o!wY%:o!sB$!#;t&S:tg03BAS:u!sq3vQ2S!u<&2S:w!#tM%5~!sq&\Q:o!sB$!sq,xg03BhS:y!sq3zQ:l!w~'n!v5$!sY'{g03CNS:|!sY3}!sY-o!#Lc+!s_+~Q:n!sC'CQ:j!#tn+;!#tn+S;0!#ux$;1!w_,2k!w_%;2O1S;!yf'!se+<!se/4!wn&2kQ1aQ;4!/Lf&6J!s3,!tb+;5Q:q!s>'S;!#Zw&!s4%7!|+-J!t<,=!t</8!sR&9!wq%;9!t0&!t-':Q:uQ!sL+;!t-$!uC$2S;<!#y5&k!t-0>!t-/!t;%S;!$^5%;>!x-1;?Q:yQ!sL+@Q;!#xm6?!sx/A!s3&!x@,;BQ:|Q!s?&S;C!sk,!te/@!sk/D!s3%;D!sk,E!w5$!s?%S;F!se3A!se/G!sL&H!xw%!#Q|$~O2S;IQ!}-'!s;$!}%-!sK-JO2Q6K!x5/KQ:q!sG-LQ!|V/6KO2S;!%\l$K!|Y1;NQ:u!s_-OQ!|D/6K!w<%!%wI$!s\-PQ:y!s\-Q!{_,;J!vx0RQ:|!sO-S!sO,6Kp,1S!sP,TQ;!s>&!|''7!s[&U!v1+Q67!#43/!sI+V!{F%!s6+W!v:/XQ:q!sA,Y!v90;!/UN%;W!v62ZQ:u!s[,[!v50!s[%\Q;W!v52\Q:y!s[,]!v4-V!v40^Q:|!sN,_!sN-WQ67!sN,`Q;V!s=&!v2%5x!sZ&a!v2,5x!v20!sI+b!v2%!s6+c!v2/dQ:q!sA,e!v21c!v2&c!v22fQ:u!s[,g!v21c!v2&c!v22hQ:y!s[,i!ub-b!v20jQ:|!sN,k!sN-cQ5x!sN,lQ;b!s=&!v2&u!sZ&m!v2-u!v21!sI'!#:E%!s6+!#:?-;p!v2$!sA'q!v21!#:%%;!#:%1;r!v2$!s['s!v21!#9k%;!#9k1;t!v2$!s['u!ub-!#9`/;v!v2$!sN'w!sN-oQ5u!sN,xQ;n!s=&!v2&`!sZ&y!v2-`!v21!sI'z!v2&!s6'{!v2/|!v2$!sA'}!v21{!v2&{!v22~!v2$!s[&<0!v21{!v2&{!v21<1!v2$!s['2!ub-z!v2/<3!v2$!sN'4!sN-{Q5`!sN,5Q;z!s=&!v2&Y!sZ&6!v2-Y!v21!sI'7!v2&!s6'8!v2-<9!v2$!sA':!v20<8!v2%<8!v21<;!v2$!s['<!v20!s[%\Q<8!v22=!v2$!s['>!ub,<7!v20?!v2$!sN'@!sN-8Q5Y!sN,AQ<7!s=&!v2%2L!sZ&B!v2,2L!v20!sI+C!v2%!s6+D!v2/EQ:q!sA,F!v21D!v2&D!v22GQ:u!s[,H!v21!$jH%<D!v22IQ:y!s[,J!ub-C!v20KQ:|!sN,L!sN-DQ2L!sN,MQ<C!s=&!v2%3`p+08!$8`-!#Be+_!t1$S<NO1S<O!s<&!sW%!#Ay%<P!#B]&_Q1aQ<P!/hk&6J!s3,!tL'Q:q!s;'Q!#BW%_O2S<Q!#BW/!t-%5!t-&!/oY$S<!/oC%<S!sz&!sx'uQ!sI&!sx$!u#$2S<T!#BI&_!sx,6!sx&!/j^$S<V!w8&V!w80Q:yQ!sI&Q<N!ui&1a!sj&7!sj&!/jU$!wG-Q:|Q!s<'!s]+!tI+!#D>%<X!sG&X!s]+1aQ!s<'!sW/9!wU-1Cf5Q6Ug03D4S<Yg03DZS<Z!v]'O2Q<QeS<[O1S<\Q!#VT%Sf0!u]&]O2S<^f=Q6UQ<YQ!s_%!zW%Q:seS<_O1S<`!wI+f8O2S<aQ2Sf!~3'S<bfEQ!sO%c!sO,@O2S<dQ2Sf@!sO+efM!sO&f!sO,HO2S<gQ2SfH!sO+hfU!sO&i!sO,PO2S<jQ2SfP!sO+kf]!sO&l!sO,XO2S<mQ2SfX!sO+nfe!sO&o!sO,`!y/$f`!sL+pfm!sL&q!sL,h!sL%h!sL+rfu!vN02!#Jr$;7eS<s!%bB$!s`%pO2S<tQ2Sfp!sK&f}!t-$!sI,xO2S<uQ2Sfx!w>'!#~q,!s%+!y~$!s%-5OQ6Xg03E;S<vg03EgS<w!#ja$FPS<x!}A$5O2S<yQ!s?'G9S<z!s1&b!s-%HC!#j]&<{Q!s\&3O2S<|O3!s^+HaS<}!s1%IJS<~!zJ$1O2!sW'1O2S=0O3S=1Q!sO$Q!sJ%5~O2S=!sM'!#q5&2S=!$AD,3J3S=4O2S=5!uJ%Q!s/+<v!tP%!t5'!sL$6!s:'|!s/&!tB+!t7,}O2S=7O3S=8!#ru%!t0%9!t0'9!t0:2O2S=:!t#'0!s='0O2S=;!so+!sl3!u00!#[2$!#tF2S=<!#[E'!#pm$!s+5!#q#$3O2S==f5!#q#,=>!s51?f2!se<5O2S=@!sV1A!s51B!s5/O4f1!ss<!vS$C!sU/!sp1D!s51EO4S=F!#f2Y!#^+E!#rO$6DO2S=G!#e$&=H!saA=GQ6dQ6e!#^:'S=I!#fb+!tq:!$0W:J_S=J!u5VeQ:ZQ6{!tR'6S=K!$-YH:HQ:Z!#ur'KCS=L!sw&7bO3S=MQ=GO3S=!#rH'8!uRC!#u,\!wE%4jO2S=O!#j\&:O2S=PO3S=Q!#t}M!#vt$=O!#vt4!u+Q!$3^P!w?$R!thG!$4jE!#h%E9yO2S=S!v61!tj:8O6S=T!v%~!v%19O6S=U!|HBQ!v%0S=V!v+Z!uy%!x\+S=W!te;:O6S=X!u|G!tV]!#}4%!s8$19O2S=YQ:EO3!tl+Z!tl;;O6S=[!#~ag!#~['8cO2O3S=\!|LOM!$4Y/9qO3S=]!zp+O8!s$%S=^O8!$:XG@i2A4__x!#pk$Ai2B4__x4!s4$Bi2C4__x5!s4$C!s+$=!s+$>i2D4__p!s\%Di2E4__p!s\%Ei2F4__p!s\%F!#@ZA!#AB'4O2S=_Q2Sf4!#BJ&=`Q:lg03KfS=a!#Kl%=b!#Gh$f3!#NZ'f!sR$cf6O2S=d!#Gf'!#l~&f5!#4Y%ef3O!$#o&3!$<H$=ff!%Pn$!$=9$8!sD&4!sD&g!$=9+Q2\Q9yf4O2f9!sX-;!sX&7!t2$!sU47O2S=hf<!uE%!#FM&9yQ2=f7Q4lO2O2f>O2S=j!t~,6!y0$f7!t{+7Q5nO2!sA%1mO2S=!#h#,!s+5S=l!s;2!$&1'!s+$A!s+$B!s+$C!$>w-!s+$D!s+$E!s+$Ff0Q4iQ2\Q4;Q4hO2S=mQ!-b+$4H!s7&nQ4D!/pE$!%K|$!#l[&f|f2p+01Bp+030p+058p!&;>&TO@!#z;-i2G2H!#sj$Gi2H2H!ze%Hi2I3H1!s?%Ii2J3H1!s@%Ji2K3H2!s@%Ki2L3H!{A&Li2M3H3!s@%Mi2N3H3!s@%Ni2O3H4!s@%Oi2P3H4!s@%Pi2Q2r8!s2$Qi2R2q!s2%Ri2S3H4!s3%Si2T3H4!u$%Ti2U3H46!s3$U!sk'V3H4!|u%Vi2W2r!sR%Wi2X2q!s2%Xi2Y3H4!$-A$Yi2Z3H4!#}=$Zi2[3H4!$&=$[!tr'\3H39!s3$\i2]2r!t?%]i2^2q!s2%^i2_3H3!tr%_i2`3H3!t:%`i2a3H3!sM%a!s+$Ni2b3H3!tr%bi2c2r!ux%ci2d2q!s2%di2e3H3!tr%ei2f3H3!tr%fi2g3H3!tr%g!s+$Mi2h3H2!tr%hi2i2r!t+%ii2j2q!s2%ji2k3H2!tr%ki2l3H!xh&li2m3H2!tr%m!s+$Li2n3H!#4]%ni2o2r!tY%oi2p2q!s2%pi2q3H2!s3%qi2r3H2!tr%ri2s3H2!tr%s!s+$Ki2t3H1!tr%ti2u2r!sR%ui2v2q!s2%vi2w3H1!tr%wi2x3H1!tr%xi2y3H1!tr%y!s+$Ji2z3H1!tr%zi2{2r!t?%{i2|2q!s2%|i2}3H1!tr%}i2~3H1!t:%~i303H1!sM$!zh&Ii312H!tq$31i322r!s>$32i332q!s2%3i342H!tp$34i352H!to$35i362H!tn$!x\&Hi372H!tm$37i381r!s1$8i391q!s1$9i3:2H!tj$3:i3;2H!ti$3;i3<2H!th%<!sr$Gi3=1H!s7$=!$6+;bO2S=oQ8cO2Q!$5n&!$5c$=o!#5j%!#}m5e!#}m0fQ9\Q!$W^9!$7n'+03IQ9kQ9mQ!$J/~bQ!$s$/=p!sVD!$InYf0O2S=q!#Z4$!$Ib-Q!$IUU!$&-&b!$F66:9O3Q:;O!$&E<f!$EZ3[Q!$Dy/jQ9Z!$&W5!tg>8Q1S!&:d$!$+/&S=r!#^A%!$+2%!$JZ8!%V,$=sO2S=t!$+K-!$1z%!$2],!tY+35Q7uQ7ufN!ts&7u!ty$!t<%3!$;e6!yQ6!$Ey,!#CSH:HO3S=uQ:ZQ=u!#CK'!#BWDS=v!#A:&!#b$$`f0f1O2S=wQ=wO3!#=N-S=xf0Q=s!vI,O!$7E/Q6JQ7u!$3H'!s1$!#\97!#B`6!#\B+!#Xc+=0!s/';!s/'3Q!#YN$y!#YL,z!s^4:!#YL/2~O2S={!s`$!s[+|!#Y%&!s/+z!s/4!sJ=!#ZV16}O2S=}!s:'yQ=6!t9-~!sd'~!tB[!#Zr8!s$3!#[#I6O2S>0f7!#YK,!s2-S>1f2!sA-!st1!s>&f4!sx07O2S>2!sl13O4f3!s\27Q=@O4O4O4!$N?{Q=YQ=PO3S>4!#ZP+1[O2S>5!#LJG!sl%>5!$Mt$>6Q7eQ=Y!#6R'S>!#R~q!#RcB!tP%!#Rc+>8!#Rc_!u|+S>9Q!#RHH!uFR[!uFB4!uF2:!#U'`!wa'S>;!#S=:<O6S><!#U'~!#U'1hO2!#U$/>=!ti;=O6S>>!tg\!$IBB!#8m'!tg&4O2S>?O3!$IX00Q1iO1O3S>@!u$+A!tbE!tHF:H!tH'!1ei%2S>BO3S>C!zJ$?!t=+D!t;`!$Dz%!#Wc&S>E!xWw!$pe$>B!t4+F!xD;>O6S>G!%84c!{F$!#=c&S>!#h6Bu!$GJ1S>I!#Z$&!s$'!#>PF!s+$A!s+$B!s+$Ci3>4__x!sL$3>i3?4__x7!s4$?!sH$!#Z,%!s+$D!s+$E!s+$Fi3@4__p!s`%@!#>DJ!#IO$=ef6!#V{'6!$tJ$!#Xu67!sA$!#XC,=h!#Xk%=iQ=j!s8$_Q2SQ1`f4f7!/5e'!t$'!#:\$Jf!$'{%2T!s7%KQ1IQ2UfCO!%^#,1`f8f9O2S>!0|t%>L!#~,/!s+P!#X^A3>!s+$?!#Xj@!sJ$@f0Q2S!#E_$2[O2Q4iQ!#Xr$=n!$o8/!#Xn'2e!sT%!#CS-p+01`p+03hp+04<p+04Dp+04Gp!%bu&!s0$IOE!#J2/!$M_$!#NS&!#J>LPO2S>M!$$j$!$MrBi!$MrAj!#JS0mQ9Y!$Mr?aQ7Q!,f6$>N!$M}$>O!$M}-`Q>N!#]{$>P!xL%!#If$jQ7Q!#yK$>Q!$0p+7Q!$0p/!sI+R!$,=$!s6+S!$0p,>TQ:q!sA,U!$0p/>!$+{%>!$BF$!$0;'>VQ:u!s[,W!$0p/!s[%\Q>S!$0p0>XQ:y!s[,Y!$0H+>R!$0p->ZQ:|!sN,[!sN-SQ7Q!sN,\Q>R!s=&1CQ;1Q;5Q;6Q;:Q;;Q;?Q;@Q;BQ;CQ;EQ!$G^$!$G>$;IQ;KQ;LQ;NQ;OQ;PQ;QQ;RQ;SQ!$D\1;UQ;XQ;YQ;ZQ;[Q;\Q;]Q;^Q;_Q!$Az1;aQ;dQ;eQ;fQ;gQ;hQ;iQ;jQ;kQ!$?@1;mQ;pQ;qQ;rQ;sQ;tQ;uQ;vQ;wQ!$<^1;yQ;|Q;}Q;~Q<0Q<1Q<2Q<3Q<4Q!$9|1<6Q<9Q<:Q<;Q<<Q<=Q<>Q<?Q<@Q!$7B1<BQ<EQ<FQ<GQ<HQ<IQ<JQ<KQ<LQ!$4`2kQ:pQ:rQ:tQ:vQ:xQ:zQ:{Q:}Q!$Q#4!$0[$:!$KQ,>]Q!$4w1!$QB$S>^!$4w/>^!$0k&6J!s3,!xS,_Q:q!s>'S>`Q!$4r7!$Q^$S>a!sM&b!zu&b!#5k/S>cQ:uQ!sL+dQ!$4m7!$OZ%>e!sM&f!{5&f!{52gQ:yQ!sL+h!$4s5!$Q#$S>i!$3f$!{J/jQ:|Q!s?&S>k!$4y5!$Pj$S>l!sc%>l!sc,m!vW$!s?%S>n!s]0!$P\->!we$<\Q<^Q<`Q<bQ<cQ<eQ<fQ<hQ<iQ<kQ<lQ<nQ<oQ<pQ<qQ<rfu!$1m$>pQ1IQ!$1%&!#nB%>qf}Q<sO1S>r!sE$!$0}%!$1H$S>sp+01F!sg&t!wp+p+01!1R%$!s0$!st+u!$1WG!$+`,!$&3D!$$bZQ!$#oJ!$sG2^O2S>vO3Q:ZQ!$#d6!#t&L!#A#4!#@c@!vUC`Q!#r}&!#rB$!ty%wQ!#rt,!#p&r!#>',p!0W2&!#oo0p+01E!#or$Jp+0!&G}$@p!&tv&\O@S>x!#=n-!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi3A3H5!#gW$Ai3B2r!#g{$Bi3C2q!s2%Ci3D3H5!#f|$Di3E3H5!#f}$Ei3F3H5!#f~$F!sk'G3H4!s`%!tc%Q!s+$R!s+$S!s+$T!s+$!#oo%!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!#oG%!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#nw%!s+$b!s+$c!s+$d!s+$e!s+$!'Jh$!#nO%!s+$!'JC$i!s+$!zA%k!s+$l!s+$!#n#%!s+$n!s+$o!s+$!%W}$q!s+$r!s+$!#mW%!s+$!'K+$u!s+$v!s+$w!s+$!x%%!#m/%!s+$z!s+${!s+$|!s+$}!s+$~pB!#l_+!s2$!w/%!wB%!wU%!#k{$!|9$!#l;&!s2$!#lY$!#lk$!wR%:!s+$;!s+$!yI-!#kl=kO2S>y!#kl6>y!#kl<m!#Cg0nQ9X!#kl:7Q!#kf~!#kf3!#Si'>vO3S>z!#Nm'{!#XVAz!%6d`!#3\$|O2S>}Q2SQ>|!#l$kk!#l$Xn!wj1qQ9W!$uw/!'gi%Q6@p+023!$uw&!%'3$!#<s$@!$~|n9|Q:ZQ9!'MlB!v~-!tS$9~Q9~!#io&f0!%xT$!vj/Q6JQ6@!$v#+@!$~B~!$~B<!z7+!#cu$~Q7eQ!#Z_+?0!#V}g!%>t+?!w4E!#V}0!$~aN!{9%4:O2S?!#TN$S?3!#T#11!%??$?4O2S?5Q2SQ?4!#T'2!wx+p!+/R$!{i0!$x@O>!#QLEp!#QLAq!#ty3V!#ty0tQ9U!|1/!&/$$7vQ7vfU!#sE&v!zY,:4!|-4:[Q:\f0!%?|+!#tb$?6!zr57v!#qQ+v!zrb:d!ys+!%+;DS?!#Lx$^Q!%'r0S?8f0Q?6p+06!%'p[>MQ5^!wsFs!wsBt!ws1wQ9T!#VA?|!#V6$?9!#V6-}!#V'+g03L!/@N/p,1SQ4!$r4$!s=+:@f2fF!wPH=p!|^E=q!#8L7!u&$!u<+!$zf&2e!#6be!#yv'LO3S?:Q7e!#:r+!t~E!~X'5nO2Q9v!#:[9!#Z4+!vm-!#>e$!#=r]!$&,H>~!#=7P!$%|&?2!#<z+!#9;6S?;!#54$!#Hy$1!#[8$!y3%!&=3$4q!#AB%O!%=w<uO2S?<!#B'6?<!#B'<w!{Q1xQ9S!#B',!tK%:!#6D%3]!w&&9gQ!%\p$<!#6^+!%?l0!%4@f{Q6dQ=P!yWB!$e3%4:!%1L2!#R6-!#5/X!%\UoQ!#=+$!%\7Fr!soH!%[aT!s_&!%[NP!s+$!%[F+Q!%[A,?2!%[72?2!%[75:O2Q!%Z|D9y!{`&49!yk'<!%Y#0Q?;!#F9Ou!#F9Xx!{x1zQ9RQ!%QM4zO4eS?=!sO-|Q9Q!#8t=p!%%`'?>!#8u,7O!#8u+!%G4&1S!s_,?>!#7K,!sZ%!&/]$!#G@2!$2W@!$&9m!y\%!$XjO7!%<[,!$P}heO3S??Q!$PuR7!#EiL!s+$!%Oc0?2!%ON+!wK%!$LQ+!%86%?@!%OB&:Sf1!#Ef2!s+$!%O+0!{P$1!#6=27OQ!&D~,!#8@:oO2S?!#`X$!#8@2A!#dW%!{F6|!{F1}Q9P!z71!|p/!$:z3!zJ'!$:_>!so$!&Ga,!s/+fO!|/6!#^\%!sI'!#FS7!#>C2!%?5-!#FF&!s7-!#N@~!#N@:p!#N21BO7S?C!#G@MQ!#Lr-9v!#Lh%DO2S?E!#GS1!yX/!,$W$!v</!#w+&!yZ0!#65Lo!#jE$!#Gl=>M!#Gd?}!yw091Q9O!#w#BR!#w#$?F!#Go%G!#w#0?F!#w#$?HO!#w#0R!}+&!%;`+!sr$!#w#-!sI'J!#w#%!s6'!%;i-?LQ:q!sA,M!#w#/?!2&n%?!%;e1?NQ:u!s[,!%;d0!s[%\Q?!%;d1?PQ:y!s[,!%;c,?!%;c/?RQ:|!sN,!%;b,?KQ7R!sN,TQ?!s='!#w#~!#w#~!#w#~!#w#~!#w#/>]Q>_Q>`Q>cQ>dQ>gQ>hQ>jQ>kQ>mQ!#s#$!#rjWQ>pQ>qQ>rQ>sQ>tQ!#qg~!#qg~!#qg-2HO2S?U!#qg~!#qgj!ty%V!#qgxQ!#pulpB213A!s+$B!s+$C!s+$D!s+$E!s+$F!sJ-!#pF~!#pF~!#pF~!#pF~!#pFp~O2S?W!#UA7W!#UA;91!#=-02Q9N!#pF;R!#pF~!#pF<?UO3S?X!#A{'Y!sdA?X!&$+a!~;$ZO2S?[Q2SQ?Z!#pFk~!#Q3W92!#Q33MQ!#Pt-95Q9L!#gM/RQ35Q7yQ7yf!#c'&7yQ!#G~':5!#Gx3=vQ=xf0!&#~5!'4W+?!/|C,O!$Z74y!#gd+yQ:_Q6N!#Af+7yO2S?]Q2S!sN'S?^!#l-$!s<+!%p&-!#@p$!sM$`O2S?aO2g03MkS?bQ?]Q?^!s+$ag03NT!s1$]Q6Up-0Q?]O2O3Q6R!#7b%2SQ1Cf0!ub$1!s4%!%,@$O:S?cQ2S!+EW%1i3H1ypB013H!sS%S?d!va%!+@/%7yO2Q:_Q?`g03OXS?eQ!#8v11C!u:$!t=,!s1:b!sS&!s~$g03P>S?f!tg+PaS?gQ1b!tg&4O2i3I1m!ti$Ii3J1n!s1$JQ1cQ1c!+At&!~T$^Q?_Q!tf83`!tfE!sJ$!tf+Q!ta'Q?gQ3`!t\,!tW%!tR&!wq$Q6WQ:]Q5~g03QES?h!+9y%!s%%4MQ4M!tA:6S!t;&4Mf0!yk%!wA%!-/n$~Q6WO<S?jOBOBO<O6g03QjS?kQ7wO1!yq'xO2Q?kQ4PO1S?l!s<&4QO2S?mg03ROS?n!$6F'76!$6F,?o!s3&!#IJ$o!s1+2kO2S?p!s4&!%aP-8!%E-,2!$z>3Q?n!/-F'?q!se&5u!s~+!s?%r!s?'|!sd1S?sQ?!0?0+!sT&tQ4DQ!sZ+1f!sZ3uQ?n!31I'?v!u8'LO2S?w!s_,2P!s_3xg03S@S?!%`#,?z!${>%!%j|&?{Q;!/FT/S?|g03T1S?}!z?$dO2S?~!#eF%1cO2S@!'$p&1dO!%Kl&!tj$@1!so0@!v3+!s\$3Q6Mg03TYS@4!t$%f1O3pB0000i3K2Ha!z1$KS@5Q!sS$Q?r!#BK+3KS@6Q!tb%45O2S@7Q!tW+45!tW+46!u|2@8!st&!tD%45!tD,!t>'9!sH&!ss&!sh/!sF$:!tF&2jO2S@;!tF,2jO2Q;7!t>1<!t>02j!t>5=!uV'p!t61>Q?n!#Z,$!vl$?Q49!y--!yb3@@Q?n!/2\'@A!sN&67O2!s\,69!s\3B!vc'gO2S@C!vc-g!vc,h!s\3D!vc1g!uK5E!vc1h!vc3F!|I$!/?f%@G!zB'Y!t|/5\!tF3H!s\$!/?N%@!#9c&5`!s\0a!s\3J!ww'^O2S@K!ww-^O2Q<Q!sT1L!ww1^!uR5M!uR02_O2S@N!uU1O!tA&5!tA$P!tA,5^!vu+6L!tw3Q!tI05!tI6R!tI0!sh0!sF$S!tF&?_O2!tC,?!%UD&TQ?`!#4p1!t@/?_!t@3!t=0!sb013KQ?y!#5|%!2U'$S@!v+%!sU&@TO2Q@N!tz'!#6P&O!sR&!%VT%@V!#6Q5!/<Q%@W!vT'x!{+03!vW3X!#O81!#OD>!s%2!$q5789O2!%Ml+!$rE-@Y!sX:7!sX+!%ME+{Q=yO3S@Z!sf-[!sf&!s/,Y!s/4!sJ=!tD36O2S@\!t>'}Q<!$tu,@]!sd']!tB`!sJZ!tL5!t:e!$teH!s$C!$u,C=@f4!$t8%9O2O4f:!$tn,2!$t21:!s6&>2!sM/!%PV;!$u=-:O2f6!t%-:!s2:3!tA:!sl%8O2S@^!tK3O!$uiC!$j7\!%N1$>BQ7i!$nR'!$k6fb!sr3!s[F!$l}+9O1!&9o'O8O8S@_!tcf!t-&yO2S@`!#QJ&@a!t$C!$mHD!tJ@@`!#u,/S@b!su`!$pK2!yI$c!#_a$!sB%@`!sB&2GO2O3S@d!tI+e!tIC!#wlV!%Ma$!t]&OO2S@f!#wiG!t|&f!$|<$@gQ!%S<0S@h!t|Z!#W_9><!woBg!$'W/S@i!$yt_!u|+S@jQ>>!$|<t>GQ!%Ql>!%Q?<?O6S@k!${:]!%PT<@O6S@l!$zR~!$zR$@dO3!#wG0@m!$}Yx!#3A$!x;-n!ur;AO6S@o!tT~!%Vd,@p!tT;BO6S@q!tTy>B!v&$!+gX&S@r!tT;CO6!tQ\!$|&<D!s|0!$za4!$zmdpB013>!s+$?i3L4__x8!s4$Li3M4__x9!s4$Mi3N5__x1!#H&$N!sc$!#nb<B013@i3O4__p!${b$Oi3P4__p!t'%Pi3Q4__p!t'%Q!#G$\!#G{$3`f!#X0&S@s!#I-'f;!#Hm1<a!s?&3O2S@tQ2\f:f4O!&;\'`f5f7!%TE$;f<O2O3!$/F+:!$NP$@uf;O!$8&&;!$|w$:O!$|w+@!sA&<!$|w2!%V<$<O2S@vfA!sX-C!sX,!%Vn0@vfD!sd0Q2=f<!%Va&!,15&]!se&9Q1`f@!t$&!$}k%1IQ<dfI!s0+K!ss'f>f?O2fM!s6&SQ2T!s7$OO!$Pu0!sM$S@w!#NA$@w!$Pq2!s+q!$~BM3L!s+$M!s+$NpB!$~TD!s+$O!s+$P!s+$Q!$~f'P!$~f$2S!&hQ+QO1O1S@!$mk$Q4<Q4I!%#-2!#O{'!2w8$S@y!#O{%zQ4RQ4Q!$5:0,2spQ@x!sV%!#i/4Q!#i/'@{!#i/+f2fJfKfufzp!1EE%!-RQ$Vp!,dw&bp!,V_%5:p!'N/&cO!#um$7i3R8__sat20!#q_$Ri3S!s8&!%Yz$3Si3T!s8'!#ra$Ti3U!s8'!#rm$Ui3V!s8'!#ry$Vi3W!s8'!#s,$Wi3X!s8'!#s9$Xi3Y!s8'!%R$$Yi3Z!s8'!#sK$Zi3[!s8'!#sW$[i3\!s8'!u&%\i3]!s8&!%[d$3]i3^!s8'!u&%^i3_!s8'!u&%_i3`!s8'!u&%`i3a!s8'!u&%ai3b!s8'!u&%bi3c!s8'!u&%ci3d!s8'!u&%di3e!s8'!u&%ei3f!s8'!u&%fi3g!s8&!#vc$3gi3h!s8'!u&%hi3i!s8'!u&%ii3j!s8'!u&%ji3k5cst!%V9%ki3l4cst!%UR$lO4!$UoO2H!$UoD94!$Uo@95!#w%08Q9K!$51B!#a:&!$Uz%@}!$510@!/oi%@!$3a%!$51'!#fe%A0!$51,!&Ij/!sI,1!$51%!s6'!$}S-A3Q:q!sA,4!$51/A2!~V%A2!$510A5Q:u!s[,6!$51/!s[%\QA2!$510A7Q:y!s[,8!$4a+A1!$51-A9Q:|!sN,:!sN-2Q7!&Il+A;QA1!s=&!$51~!$51~!$51~!$51~!$51~!$51~!$51~!$51IjO2SA<!$51~!$51k!ty$=!$51~!$51~!$51~!$51~!$51~!$51~!$51~!$51'96O2SA>!$516A>!$51<8!#=-09Q9J!$51;S!$51~!$51<A<O3SA!%Q\'A@!sdAA?!$51a!~;$AO2SABQ2SQAA!$51j96!$51X9!$513I!$510<Q9H!$51/SQ31Q7zQ7zfS!$51&z!u`$!#CA$6!$uX<h!$uX/AC!$uX5z!&}83!sQ$DO2O2SAE!$55%zQAE!#:4'Q!$VPXf!#XgY9eQ7jO7SAF!sg,k!#94I=!$f,&h!$es$7o!#R:,f!uY$GQ2Sf!$/A6!#8F,=f0Q2\!wV%ACO2QACf\p+06D!$er0!#HYPj!#HY$1!#HY>;!#HYA<!~Q1@Q9G!#HYB!$-[%AH!#HY$AI!#HY0AH!#HY$AJ!#HY1!$0/%AK!#HY,T!#HY0!sI'L!#HY%!s6'M!#HY-NQ:q!sA,O!#HY0!3S'%AM!#HY1PQ:u!s[,Q!#HY0M!#HY%M!#HY1RQ:y!s[,!$V<,AL!#HY/TQ:|!sN,U!sN-MQ7!sN-VQAL!s=&!#HY~!#HY~!#HY~!#HY~!#HY~!#HY~!#HY~!#HYH5VO2SAW!%IM~!%IMk!ty$X!#HY~!#HY~!#HY~!#HY~!#HY~!#HY~!#HY~!#HY+>O2SAY!#HY7Y!#HY<@!#=-0AQ9F!#HY;T!#HY~!#HY=WO3SAZ!#HY'!%y\AAZ!%H+a!~;$\O2SA]Q2SQA\!#HYk>!#HYXA!#HY3E!#HY0!'l@'!#H^/TQ35Q7{Q7{fR!#H^&{Q!#H^+7!#H^<l!#H^0^!#H^5{!$VR+{!$wj+?7Q?8f0QA^p+06CO!%=p]V!#g#EC!#ELADO4eg03U=SA_!vK%O2O6!s$_g03U^SA`!t5/!'q/%UQ9bO3O4SAaeQAag03VeQ7q!tb,7Q:8O3!sU&9DQ!'qp1!'r&'!'rW'!'sE+!sJ+!'t2&!'t_'!'uJ+!sJ+!'v7&!'vd+!'wO'|!sS3!'xy+!'yN'!'z+'!'z_'!'zq'!'{O'!'{|'j!sS4!'}\'!'~1'!'~t'!+#G']!s\4U!{%'!$>SD!s$?SAbf0O4Q!wg+7Q:8QAbO4SAceQAcg03X3SAd!ye$=Q1Kp+07:Q1RO2SAe!4Sy3!sD&YO2SAfQ1!%vg$O1O3SAg!sN6]O2SAh!sN1i!sN6_O2SAjQ1oO3SAk!sG6sO2SAl!4+_,SAm!sM6wO2SAnQ1xO3SAo!sG6{O2SApQ1~O3SAq!sG522O2SArQ28O3SAs!sG6;O2SAt!uI1u!sN6<O2SAvQ2DO3SAw!sG6FO2SAx!so&!'nb$Ay!sN6IO2SAzQ2MO3SA{!sG6OO2SA|Q2RO3SA}Q6MO2SA~O2SB0O2SB1O2SB2O2SB3O2SB4O2SB5O2SB6O2SB7O2SB8O2SB!,o?$6nQAdQAgQB9p+06j!s4$iQB8p+06f!s4$kQB7p+06b!s4$mQB6p+06^!s4$oQB5p+06Z!s4$qQB4p+06V!s4$sQB3p+06R!s4$uQB!t>$N!s4$wQB1p+06M!s4$yQB0p+06L!s4${QA~p+06K!s4$}Q6Mp+06JQ1Q!$D^&!s$5!vE,AeQ1SQ!'jA':!'jAb!'hf&=t!s/&?!s8'!'il/?\!&sb$1CQA!t%&QA^!sm,5Q!'i2MB:Q8PO2O!+qo,=Q!}6$Q:2QB:Q85Q8gO1SB;O2O1SB<!sO0hQ!s72j!s`-4Q8bQ8QQ1mO1SB=O2SB>!t94l!sW-o!sD4n!sD,B=!sD4p!t;1u!sJ$SB?!sO4r!sO1oQ8QQ26O!z~$@!sT4t!uK3v!se-Z!sU4x!vK02|Q9BO1SBAO1SBB!sT4z!sT-S!sD4|!tw1T!uH&C!sO&6M!#E2$!s$7SBDeQBDeg03XNQB:!zQ%5OQ6m!$jr$YVSBEO2SBFQ!-4P$BEQ1PQ8PO4Q5OQ!s=0XQB;!s=6\!s=9^QB>!s=6rQ8o!s=6vQB=!s=6zQB?!s=521QB@!s=6:!tX9cQ8Z!sT6EQBB!s=6HQ8S!s=6NQBCO4Q5QQBFO!#;l=SBGO3SBHeQBHQAdQ1IQ49!%Pn'!'|BR!s%~Q12Q2!3tP3!s$3SBI!sIC!s$ASBJO1SBKO2SBL!#e'$!#`T'2CO2SBMQ2SQ2CQ!sJ%NO2SBO!sM&4c!vX$!#5y%6PO2SB!s'$Q!sG'DQ2!%Zr,!si%RO2SBS!t8/p+077O2SBT!$7'%7!+LH$BUO2SBV!tc0!&VN8!,'I%SBWO2SBXQ2SQBW!x>&B!4Q1$BYO2SBZO2SB[!u]1f!sk/SB\O2SB]!si$\Q!s\%^O2SB_!tV4!'zs=!t_+`O1SBaO2SBbO2SBc!s~$b!s~&dO2SBe!t\1h!t\1fO2SBg!s\$fQ1MQBIO1SBhO2SBiO2SBj!sd1l!sd1kO2SBl!sd$k!tB&mO2SBn!wE36O2SBo!&;2'!sQ%pO2SBq!#?%$BrO2SBsO2SBtO2SBuO2SBvO2SBwO2SBxO2SByO2SBzO2QAdQ49QBL!#Le%!%Xp4cO!%Xp5!#nR\!#n0;?0O7SB{!#_XH!+VU-!zi%!%lR'B}!#nfO1If1Q?3O2SB~Q2Sf!{a&C!#nQ8!%U:+!v52O4QAdQBOQBz!s/$MQBN!vIy!v6@:EQ!%P<-Q9eO7SC1!vsI!$^P%J!#c7+!veOQ2\Q4lf0O!2$L$C!$kY&:Q!#rC,!vj07!'xZ&4g!yz~!yz/!#ZKE!$TW'O7SC3!vWI:JQ6dQ!zA+!z>U!'r~$!2WG$C4Q2SQ:Q!zF$!#un9Q4l!vZ$O2SC5!vd;!zQ&QQBy!~D$cQBP!~D3e!'so-H!wL~!wL/!'wG/!~EGc!vw\:eO2!~4%6P!zE;c!uz>!vb&SQBx!vb$DQBR!vb3!+Ed0O!#6,~!#6,-BO7SC6!vf+!#5MWDO2SC7Q!#5C:D!uP?!v9&VQBw!s/$TQBU!udy7cQ9e!$ZD-f!#4IR7lf1O2!+Jq7!$P\'9!#@W$C8!s3$p+06L!x9~!x9/!+j&0d!x6U7m!{L'2[!#3::S!#>|%!#V'$!uW8!x@&[QBv!s/$XQBZ!#w47!#s`5!$v-$<vQ@Z!$xX$C!'G~&!s/>!$yP+!'I}':Q=0O!'Hq1!sh9!$w>8!$vf7=D!&l<E5Q=AO4f5!s=5=!$u2H!&j3sRQ!&i^>>9Q!'?Qv=UQ!&h\>>;Q!'=q_>=Q!'<k/!~hRfQ><!sdE!$u_,>H!$eBh!$dcB!|0E!$bp'3!$bp$C!$cI$2\Q=gf!-BE$!$b7$6!sN&5!':Y$C;!$bl35O2SC<f7!s[-9!so$e!sQ-C<!$cg%!s]'Q2=f5!$be&<!s?%=_f!'y{%2T!&bH&2TQ>JO!$acJ!#~\[pB!&`C%4Z!&`9E!#PL&:O1O1SC=!&`@0cp+03kp+04?p!&`;%4Jp+06JOA!#7i7!wf3!#4>1=;Q@ZO3SC>!#46%!#3s&!#3e2B!#3S'=Cf3!%%D-!#8]Z!$mg86O6SC?Q!&nPF!&m]D!}Q;FQ=R!#BxJ!&k/$!#N?%YO2SC!$u7'CA!|{^!%}M3!s%,If4Q!&i8$0f3!&i822f3O2!$m&$!$j7&4!'BX&!sZ$3!sC$BY!{?:!{,=!%~'+C8Q4X!&g\%9Q!zB2!z-%I!#<E$9!#<E5_QBu!s/$]QB^!#Dr12S!#X%+!{H&B!%:5$CBp+06!#Hh~!#Hh/c!#HhP!xc+!#@BHSCC!#@E-<]!#@E&!w]0!#@E'SCDf!%>M&CB!v';!v}&eQBt!s/$cQBdQ?kQB`!%N='BaO2Q?lQ?mQ!%M}-!'kF,SCE!%M}-CEO2Q!%Mr-!+4-%!yS1Q?qQ?sQ?tQ?uQ?vQ?xQ?zQ?|Q?~Q@2Q@5Q@6Q@7Q@8Q@9Q@:Q@;Q@<Q@=Q@>Q@?Q@@Q@AQ@BQ@CQ@DQ@EQ@FQ@GQ@HQ@IQ@JQ@KQ@LQ@MQ@OQ@PQ@QQ@RQ@S!%@R+N!$o%$CF!%@R-CF!%@R-@z!u'2@WQ!%?bX!#5z1!%=Y+0!%?T/CG!#C'&!s/4!#Cv+!'iD%Q=6Q<|!sb-H!sb<!s/Z!swA!%=2H!%<jDCf8!#E6,8!%<h=8!s6&>0!sM/O!%<h@@^!'f</!t:;3!t:;2!t:3!#:=D!%9~D!%9Ff!%8qD!%5rr=XQ!%5E>@jQ=[!%4pu<!%4pB!%66H!sf;ZQ!'&H0!#G{R@k!sd\@nQ!%5^]@pQ!%3P]>FQ!%2`/!#Ic0O!%03o!s+$L!#@2/B!#J%9B013O!s+$Pp!%/N[!%/6%]!#7b/>KQ!%-}$9f4!&7'-8!&D5$9!#AE'9!%-`$8!#J@,=Q!%/7'!%-`6:O2SCIf>!sX-@Q2\Q@u!#Jr-I!%-#%!#Jr-:!#Jr&!'+T%<afE!$ZR->O2SCJfG!si&J!%-W&39fK!#:S'1`f<f=O!%,{p!#KbA!%,o4!%,c]!5-7$!%,I&U!%,L;Q!#=I%!54S$SCL!%,I7!sP%!#tZ4!,]&$2O1SCM!%,F/HfIfvp!3JS%4Cp+04Wp+04_p+04cp+04gp+05;p+06dOM!#Aw+3R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$k!s+$l!#\a1Q!#?pC=0QC>!#[y'!#Ni:!s+4!#;m&4Q>0O4!%R3/!#[t6!sU'!#<T26!#>C&@!si/!#<TIe!#8@ZTQ!%D6]@rQ=U!#6t^=X!sd-!#OV&!#6dd!#6X1!#5z>!$W%&1f3O2Q1`f4!#Xd$NO3Q1If7!#5C%1Q1`f5f!#P8$!%;d+2\!sV%f9!#P?-5O2!%={$SQCN!#P9<!#3bM!#3V0!#PQ$!%9e-!#OR%!%b=$Q4L!%98%CO!#Ke$!~^5:!$$:%CPO1SCQ!~a-!~B$Kp!'9W&LO=p!#M;4jQBs!s/$gQBif]!#PVa!$lM,!#}CLh!%X>,!#u}SSf!#NF&!#PF%h!#uy;!#TS%OO2!vm%6G!#PE7nQBr!s/$lQBm!#TD5l!wp1!+?+%CRp+06F!#TD6QCCQ!#Qn-R!sU;!tO&qQ!$A1$BoQBp!tO4p!%wu$_!#k{$8p+06K!tDE!sR$!sY=O4!$Ax;Q!$,B,g03Z^SCS!$Av%;!$Avb!,'F%QBW!s/'\!s/'b!s/'f!s/'k!s^,6!$AgNCTQ8LO2SC!5//%CUQBK!~U'!$0J'CSQCTQ8MO2SC!5/2%CV!sO>NO2SC!+Xd%CWQ6P!sO;OO2SCX!sO&X!sx>gO2SC!57m$QC!58/-!sO3hO2SCZ!sO&ZQBY!sO;rO2SC!%FN%C[!sO=93O2SC!53C$QC\!sO>:O2SC!#ZB$QC]!}q%!sO8BO2SC!%s'%C^!sx=BAO2SC!%r7%C_!sO'!$Am:SC`eQC`eg03[bQCTQ5OQ6m!&'?$O2SCaQ6o!&'M%8LQBKO4SC!y`$!s@0M!s@&c!s@4NQ6PO4SCd!s@4O!sZ&e!s@4gQ2[O4SCf!s@4hQBYO4SCg!s@4r!s@&h!s@393!s@&i!s@4:QBhO4SCj!s@4B!sZ&k!s@3BA!s@&lQ5QQCaO1SCm!|B9SCnO2SCoeQCo!#3G$eQ6Meg03\k!~M&<!~Mc8!s@'!$=\79!#:g$!s{'f!s=/!s_-!$<e=!sh&!sl/h!sl6!#7h'!s;-!#4<%!#3\KQCmO2SCpeQCpQAdg03^4SCq!$YO%;!vP&=!vPc9!vP7C=!uV+CB!v87CQ!sG,O!s/'R!s|,8!#6=OrQ6og03_<SCsQ5pQ8YQ!,_[$8cO3SCtQ8yO4SCuO4SCvQ1IQ!u}-!sc$Q!s^&\!sP&wO4SCx!sP?[!sP&!s'$z!sP?d!sP&{O4SC|!sP?l!sP&}O4SC~!sP?v!sP%D0O4SD1!sP?{!sP&2O4SD3!sP>90!sP&4O4SD5!sP?7!sP&6O4SD7!sP??!sP&8O4SD9!tv?!,c8$K!,c8$D:Q6hO4SD;O4SD<!s^E!,]J%D=!s^&>O4SD?!s^D5^Q2HO3SD@!s^&AO4SDB!t>EHQ2jO3SDC!s^&DO4SDE!s^EjQ1MQ5gO1SDFO3SDG!sf&HO4SDI!t~EVQ5ZO3SDJ!s^&KO4SDL!$G#$D!s'$NO2SDOO2SDPO2SDQO2SDRO2SDSO2SDTO2SDUO2SDVO2SDWO2SDXO2SDYO2SDZ!$G@$!#;C$2Q!#Z6&Q2P!$tE$2_!&=g$CPO1SD[!#;l&!t2$\!#ni+!+{=&D]!sH&;0!#nW28!#nW5SD^!#nZ6!#nT,!#nf$!#nZy!%^P&D_!tv&@y!&/|7R!uS&`!sU&!&4s2Db!#nk-Q!#Oc'!#Kp2!#U7::B!#}%-SDc!s5/!s20!$208!#U@&==!sn1d!sd1O4SDe!#vrC!s=9!$GvE!$xL$>5Q9{O3SD!%yi'!#TkA!t$F!'n{/!6T]&O3SDg!t24fO8SDh!+PfD!#V19!t[F!'vR+Di!$%<:5O6SDj!#W_[!tTF!'u`+DkQC?!#{TJ!sc&!+HL&SDlO8O8SDm!#XbS!$%69!~N&`f2Q2!#Jr$?rQA!3&#%SD!$?~%Q1IQ@t!$%<&@t!$1H,1`f!2Nz$!|r3o!#Wx?!$%3+!#c_$!#c/-Q2PfDp+04ip+05=O8!#Pr+!#b3~!#b3Y!%:4Mj!,-0'DpQ!,2w';GQ!,2b/G!#W0&;H!%@z,DqQ:q!sC'SDrQ!,2O:B!$#c,Ds!sU&t!#M1$Dt!#7{/SDuQ:uQ!sL+vQ!,2D:C!s{/w!sU&x!xs%Dx!%Ab0DyQ:yQ!sL+z!,2D8D!sx/{!s3&!%AW+D|Q:|Q!s?&SD}!,2D8E!sk/~!s3%D~!sk+E0Q1aQ!s?&SE1!se3F!se,!sI&2!wn&!sF%G!t,-E3!'f917H!sZ&!,7i'_Q1aQE!'Fu&Q6J!s3'SE5!x8-E6Q:q!sA,7!'f<77I!t+&!#ZC$SE!,7Y%E9!t,&!ss':Q:uQ!sL+;!'f<77!5z~$SE!6Hz$SE=!x$%E=!x$1E>Q:yQ!sL+?!'f<47K!sp&@!vT&!wx,EAQ:|Q!s?&SEB!'f<47L!sc&!66&$SEDQEC!sf,E!v]$!sB'!,79&!&G,%SEGQ!%F}Nf5!'eF$EHQ!+tB,!%J#$SEIf=Q<[O1SEJQ1IQ!+sv&!vx%SEKfE!'fN$EL!sE$!+sl%2!%~O$EM!%D$%!$=J7!#mY2!+:z&<z!s+${Q={!+oa&Q=3Q!+mY$SEN!#m}3SEO!#?o7!#?'2!s+%Dd!#?j:!#?l=Dc!#?W3EP!$7KY=HQDjO7SEQ!#<3C!s=9!%EjJDf!%ET:!u#QC?!t6A!+7A$!$_\,!tmI!+_Q%!+IN'ERO8SES!#o+U!$?X:IQAGf3O2SET!%hN2KO2Q1`Q=cf4O2SEU!|k'!$I4'=f!$@+03!#JT+SEV!}@'W!#=`-!#=WDDQ2Sf!''R$f!3N?+fLf2fQp+051O8SE!%EZ$!#gO%!s+$!%GX:!%Ch~!%Chi!#iF$!#A7&Q:2QCrQ8TO2SE!%CO&!#NV%EY!w$,O2eg03`BSEZQCrQCtO2eQ5pp-0Q6r!#PS%CuO3g03aGSE[!#Pt/k!sG-SE\O4Q!sl%E\O2!2o0,101eQCveQAdQCxQD!+Mc6!'5&':!#7S&]O!%Z<&!$b&$E]!$b&@QO3SE!%JJ$!x@&SE_!#rSa!$ai,!|o@!'Q}$!|o-`!#rNOC!#wh+5n!{a+a!{R4!$bF5!ul$b!ul/O4!%Ib'!x~6PO2SE!,B@$SEdO2SEe!y+'c!tK/fO2e!x<&8\!y&7wO3Q!x};wO3SEg!x},g!x}6x!x}%zQDY!#V;+6?!zc%5t!#=a$!x+b!$r%PN!#wQV!$qp+T!#wD9!$qp,i!$K`o!$q#KK!z[0!uUQ4!}J$!#xX$!uU8!$pa,i!#vx4!z?5ZO2SEh!,mA%!z9'h!,n0$!#4?%!z6'[!z67y!z6>yO3SEi!z6,i!z66z!z6%|QDX!z6,1!{_$\Q:!++/%D[Q!#]0+!#\D$n!,X2&!sY&;4!#]32!+,e$!$Ld8!#]&~!#]&1D_Q!#\:,Q!#\4>!#BT&!#Bj8!,0@'B!$2A-!$2O0O!&\sZDi!z{+!#Ya]DiQ9r!#A<,!#W1$!#@bK!$&N'CQ7nQ!#VW&SEjQETQ!#W+,!#VI4!#?g3=!#:/0Q1ffG!{z%5!{z,!#V$~!#V$Y!%hdLDpQDqQDrQDuQDvQDyQDzQD|QD}QE0Q!#R#$!#Qb$E3QE6QE7QE:QE;QE>QE?QEAQEBQEEQ!#M\$!#MQQQEHQEIQEJQEKQELQ!#L^@!#Kl,!#JZD!#J;~!#I'$5!#J;:!#HQn!#HG,f3Q!#H5,!#G`NQ!#G9~!#G9~!#G9NbO2SEk!#G91k!#G9/!#9x&d!#9x6{!#9x={O3SEl!#9x+l!#9x5|!#9x$~QDW!#9x+>P!tZ%>O!#9x4D]Q!#oJ2n!+Jm&!se&7QO2SEm!&vA+>N!#:#2!#o}~!#o}4!$I%&En!t_&CK!#o}7!6AP$SEo!sU&p!#f11Eq!#o}H!#nS~!#nS'>vO3SEr!#mG2!#:_/!#i}w5^!zj$!#iq'!#i?^>NfEp!0|8%5>!#i?~!#i?]i!s+$!#:C&>QQ>TQ>UQ>VQ>WQ>XQ>YQ>ZQ>[Q!+P&1!#:C~!#:C~!#:C~!#:CGEr!#:C~!#:C5Q>w!#:D~!#:D~!#:D~!#:D'kO2SEs!#:D1s!#:D7l!#:D6}!#:D=}O3SEt!#:D+t!#:D5~eQAdQD1QDV!#M>,}!tZ%?9!#:DG!#9iF!#9]$!#9o-!#Lde!#8yxDk!#8A~!|-$j!#8%_1|f>!#zB~!#zBo!#6UL!#7{v<\Q<^f=Q!,bZ&!#p}'!#{,$!&5c$!#Z>-!yb&!$wA1!#pO';O3SEuQ!#pB5!$10=Dc!$^_33!%;H%!$1$1!s2+!zyZ!#8UJ=Y!'+`+=M!,Wf&EO2SEv!'2$'!#T]D!#9a@v!,Zy/!#UQZj!#N4A4!#p9:ER!$_gW=!xw0!#N&'2Q!,Mf'1O2f3!#|C+!#NK'2T!$_N$5Q2\QC:!#oT&!#oB&!#;?Ff0Q49fCp,1SfDfIp+02D!~C%!#;K$!#;Q@!#:y~!#:yUuO2SEw!#:y1w!#:y7v!#:y5D0!#:y<D0O3SEx!#:y+x!#:y4D1!#:y$3QDU!+$b0!#nC'?>!#KU%y!#nC/9QEy!#nC2!%`I'e!#f[o!%`&J!+-]%!#n8+z!#f^OB~!ue$!#q&&{!zD4!%_n0e!#f`3!'~~0!x[6oO2SE|!$'Z%!x['|Q5~!x[5{!x[72!x[>2O3SE}!x[,}!x[63!x[%5QDT!#@V+?!/dO%?G!#StJR!#St/RO2SE~!#St+?F!#St~!#StAEnQ!#S+~!#S+S?UO3SF0!#S+~!#S+82H!#S+l?F!#S+~!#S+w?IQ?LQ?MQ?NQ?OQ?PQ?QQ?RQ?SQ!++/1!#S+~!#S+~!#S+~!#S+GF0!#S+~!#S+6?V!#S+~!#S+~!#S+~!#S+'~O2SF1!#?10F1!#?1690!#9T64!#9T=4O3SF2!#9T'F2!#9T55!#9T$7QDS!#9T+@~!tZ%@}!#S+k!#eojn!',A&!#:h&SO2SF3!#:h+@!'g]1!#9T~!#9TWA<O3SF4!#9T~!#9T9j!#9Tl@|f3!#9T~!#9TuA0QA3QA4QA5QA6QA7QA8QA9QA:Q!'0R1!#9T~!#9T~!#9T~!#9TH4!#9T~!#9T6A=!#9T~!#9T~!#9T~!#9T&96O2SF5!#9T15!#9T77!#9T66!#9T=6O3SF6!#9T+6!#9T57!#9T$9QDR!#9T+A!00'%AI!#9T~!#9TZT!#9T/TO2SF7!#9T+AH!#9T~!#9TfWO3SF8!#x0~!#x09V!#9TlAH!#9T~!#9TxKQANQAOQAPQAQQARQASQATQAUQ!&yM1!#9T~!#9T~!#9T~!#9TH8!#9T~!#9T7X!#9T~!#9T~!#9T~!#9T'>O2SF9!#9T19!#9T7?!#9T68!#9T=8O3SF:!#9T+:!#9T59!#9T$<QDQQ!&Np$?wQE]!%I'&!%%L%2SF;Q!1c+%3bKSF<!t@+2M!&jF$6hO3SF=!$N-&Q!#cwW!+cL,!#l`9?1QE`!$KFDQ1CQ?E!uE$5QEa!$K=0!+cZ1QO2SF>!sd$!#f5&AdQF;QF=!uB&!u?3!#q?%!uD+!}%@9!$P#$L!#9E&!u-:QF;!+yK0g03cKSF?!w0,LQ35!#gxa!/[E,?1!#gKO9iQ?5!}m4=Q!$X|0!$Xy~!$Xy,!#=A$9|!+qT$F@!$QR]!$Y+%Q?4!#h]+!u]7b!u]5Q6Ng03dZSFA!/ce'!1ot$!1q`+5~O2SFB!1Y8+FAQ4MQ2\g03e4SF!-Z='!1Y=/!+E|'!z9a6|Q7e!-T2+!z9=B!z9'SF!'<\&8SFEQ!1kO'2LQ6!$vi%6tQ1`Q2LQ:]O2SFFO2O2p+01hf1g03eVSFG!s[-sQ1<f1O2SFHO2SFIQ2SQFHQFFO2SFJ!#3m$!s<+!s~%!$o2$O2SFKQ?bQFIQFJ!sJ3!+Id,5~O1SFLO2SFMO2Q?cQFIO1!+Nj=?d!tP$H!+JC%!tg%NQFFQFM!+LV81!+LVE1!+LV<1!+LV9SFOQ2L!vE$!1lC$LO2Q:]QFLQ?j!+Ka$f0O4QFKQ?k!%Bk2=!%W>%FPO1SFQ!#9O%4MQ!s7%RO2SFS!%5-,!,]>%F!$QJ&;=!$Vy-;!#nz1SFU!%|Z~!%|ZB!$CP&FV!tn&Eo!$D#7U!$zf,FW!u93X!#Jr$Q!#Ji8!,$AD!%/;V9!}%$!+~hJHQ6dQF!$$,5!tIW!&Rl$!+2++FY!tLG!'-',SFZ!#D0H!{}'!~D$9~!,$9$Sf!{k$9!+Y]%F!7^z,f1!,$9$Sf2Q9w!~:%\!#D14f0!#36%LO2!$p|+JO3SF]!#6|+!$44~!$44Xi3m3Hx!'mP$m!#~j%!1ye%O8!%[&2Q!$jD$2KO2SF^O2QEf!#5\%!#B@%Q!#B;,1SQF^O1g03f=SF_Q2=Q5n!%4>$1!#BR%!#DQ%!#D1/D:O4!#DY4;!#DY=;O3SF`!#DY+`!#DY5<!#DY$?QDP!$q28!,M,,!%N&,!x{$!,jc%F!6,O%?{!ub3<!0Jh&!u\&!/A3$O1SFc!u_-!vs$:!#F#%4DQ!sv=;!0JG'!#Eo$d!#Eo~Q6`Q7fQEz!#EoN7nQE{!#?R0Q!#E]4?{QFd!#E]f!#X2$!#>JD?{!#E]0Q!#EX,!xC+35Q!$umn!$--QC7Q!$,{6!#C&2!#@N'!2+W'!zV/!#@L$e!#@L,Q!#@G'!sK+!#>Z$f!#@C&eO2SFg!}e&!s<+a!#5#$hQ?bQFfQFg!sB,!t?/!#@1$i!#@1%fO!#@1GFNQFeQFi!#?~_F!5Dt,!s/+!+f`%!s5&!#?_9hQFQQ!#?,'FTQ!#>U~!#>UAFVQ!#=hz!#;pH??!#=>4!#;xV!-K0$!#;w&!%6{%SF!#s`$!#;^6Q!#;E~!#;Ed!s+$!#;>8!%#&,1IQ!$~d/!$7a+!#7g;SQEdO1Q!#8P/!#;13=!#;16>!#;1=>O3SFk!#;1+k!#;15?!#;1$BQDO!#9c%EmQ2\Q7!7}@0!%Yz%2SFl!u587QO1SFm!#9~-n!#9~~Q!#i_H!,l\+Fo!sVA?X!#S`0!#:}M!#iM'!0i]%FpO2SFqQ!%,z&!vV%r!vn&!#;LAFlQFn!#;Lf>vQ7eQ?U!#RpCl!#;L<!,cu$!#Y~kFo!#Y~RFq!#Y~~!#Y~T>z!#Y~%s!#Y~eFp!#Y~N!#WJ-7Q!#WJ17Q!#=|%t!#=|77Q!#=v%u!#=`&tO2SFv!#=v%u!#=Z+!-8l%!#=~$wQ?bQFuQFv!sJ3!#=x$x!#=x%uO!#=xKtQFx!#=xb7Q!uw$!,#;$Q!#=f9w!#=f~!#=f~!#=fP!~aAz!#TPTs!#>8hQ>|!#S2/>!$L1$SFy!#>:~!#>:~!#>:=!#RR4!#8V$z!#oN'Ec!#8T%{!#<D,!#<99Fz!#P&'2H!,pI%!#>U>@!#>U6A!#>U=AO3SF|!#>U+|!#>U5B!#>U$EQDN!#>U&~Q2\Q7S!#>U0!%pq$2SF}!#>U8RO1SF~!#>U,G0!#>U~!#>UI!,:k+G!#8EAA?!#>UaFrO2SG2!#>K+jO2SG3!#>KI}QG0!#>Kf?UQ7eQA<!#>KC}!#>K=R!#>KoG!#qKSG2!#>K~!#>KT?X!#>K$G4!#>Kfr!#>K[R!#>K2R!#>K$G5!#>K8R!#>K$G6!#=i%G5O2SG7!~2%!s<+!so%!#>K'G8Q?bQG6QG7!sJ3FLO2SG9!#>K$G6O!#>KJG5QG9!#>KcR!uw$!#>K$R!#>K8G8!#>K~!#>K~!#>Km!#LO%!#>KNG4!#>Ki?Z!#>K/?Z!#>K$G:!#>K~!#>K~!#>KIF{!#>@/jO2SG;!#>@-!#;|8F{!#>@+j!+Xr%!#>@>C!#>@6D!#>@=DO3SG<!#>@'G<!#>@5E!#>@$IQDM!#>@%F3Q!#ih1DF!#X%/2\Q2j!s;$SG=!#>N8SO1SG>!+9\$!#>N$?!#>N~!#>NI!+D0+G@!#8HF!/GB'!ub%A!+u]$!#>d]G3O2SGB!#>d'!vw-!#>aAG=QG?!#>afA<Q7eQGA!#>aBG=!#>a=SQ31!#>am@!#>aSB!#>a~!#>aTA?!y?&3bO2SGCO3SGD!#>leG3!sx$!$19QQ!$14-!,{{%!$0Z&!to%E!$144Q!$1/91Q3b!#<f%!sb%F!$1:hGC!z@DE!z@'SGG!2iH+!#AF'S!#AF2SQADO2SGH!#AF8S!#AF%!$0F&G!s4$!$1$%G!$0\,7S!ua$!#AF$KQ?bQGIQGJ!sJ3!#@2,3bO1SGLO2SG!$1$%G!$1$IFNQGHQGM!#AVcS!v/$!#AV$SO2QADQGLQ!,UzM?i!x[&GFO<!#B4-K!#B4~!#B4~!#B4mA?!#B4TD!#B4iAA!#B4/AA!}?&N!#B4~!#B4~!#B4IG;!#B4-!#?j1!#?_9G;!#B1'DF!+RJ%!#B1>G!#B16H!#B1=HO3SGO!#B1+O!#B15I!#B1$LQ6!#B1'7!#B125Z!#B12!&J+$2SGP!#B18TO1SGQ!#YY-R!#B1~!#B1J!+=`'GS!#B1O!ub%T!#B1c!#qF$VO2SGUO2SGV!#B;'!w%-!#B;BPQGR!#B;gWQ7eQGT!#:yCP!#B;=T!#YvpS!#B;SV!#B;~!#B;UZ!#Yv%W!#B0fU!#Yv[T!#?V2T!#Yv%X!#?V8T!#?V%Y!#?V&XO2SGZ!#4n%Y!#?2,T!#Yv,[Q?bQGYQGZ!sJ3!#Yv$\!#?F%YO!#?FKXQG\!#?FcT!uw$!#?F$T!#Yv9[!#>h~!#>h~!#>hnZ!#>hTW!#>hj\!#>h0\!#Yv%]O!#qC~!#qC~!#qCOVO2SG^!#>s-!#<T1!#<I9G^!$BD+Z!+Kq%!#>s>J!#>s6K!#>s=KO3SG_!#>s+_!#>s5Le!+>Q?!s$%g03f]!t2/!&t<$!t5$O2SG`QCuQ5OQG`QCw!s/'y!s/'{!s/'}!s/&D0!s/'2!s/'4!s/'6!s/'8!s/';!s/'>!s/'A!s/'D!s/'H!s/'KQ5QQG`!'K_DSGaO4SGbeQGbQ7pQ6mQ6mQBEQ1CO2SGcQ6SO2SGdQGdQ6mQ!s7$p-0f0!sM+p-0f1g03gfSGe!1]a%6oQ1=Q6SQ!+T`'!&p-$C!&p-b?Q!&p-5!&sX'!2'A$Gf!&s[4!s@&gQ!&pL5!&s^4!2+G'O2SG!t['!&sa'!sr&i!s>'l!s>1j!t|,>Q!&q-Lf1O!75I$1f!-%D%n1si3o1kn200113H00012113n13oi3p1a!s?&p!s?'H13JpB013pSGkQ6o!wt%Q6o!wo%!&q|$O4!+X}+SGl!yG$d!sS7PQ2KO4Q35O4SGm!sN=ZQ6A!sN+n!sN@E!sN+o!sN=b!ts4p!ts@T!s{+q!sN&!s/+!sW6k!t+4r!u%@>!t++s!tT?5^!sN+t!tT't!sW=u!tT4u!sS=o!uZ/v!sN=~!s{4w!vW@H!s{+x!u%'x!sW<96!t+4y!t+@jO4Q3!sN$z!t+'z!t+=>!t+4{!w5@V!u2+|!t+'|Q5QQGdO1SG}O3SG~O3SH0O3SH1O3SH2O3SH3O3SH4O3SH5O3SH6O3SH7O3SH8O3SH9O3SH:O3SH;O3SH<O3SH=O3SH>O3SH?O3SH@O3SHAO3SHBO3SHCg03hkSHD!#5N%1nQ1`Q2=Q1aQ2=Q4HQ!3Pe+HE!+|q$HFQ1fO2!s@/GQ2Q!#a4'4M!u}+1SHHg03j6SHI!#D'%HHO2SHJ!#MDf!$kS%!3RLC!#cE,!u&+!#MV0SHKQ!0uW-!u^%L!0U7+1eQ2TO3SHMO1SH!&]A'!sV+`Q3`Q1e!v7%!-]7-!sp%O!&_z,HPQ!0uA-!sG%QQ@!0Lw+QH!9LE%HO!sE$!#K0&SHRQ!0u1-!sa%SQ2S!tn&2SH!&_y&1e!sl&\QHO!&_a0HUQ!0u+-!sl%VQHM!uL'f!&_R-HWQ!0u#-!sT%X!sT,H!$Ri+!sZ,YQ1f!sC'!0\>&1eO2Q!vY+!0\;'1eQ2P!0\0'!t,%ZO!0XX/!sc'!vA0!'8]%HZ!vA0!0\#%!t:%!v&/Z!v&&ZQ!0Wj2!sU+!uH'2PQ!0WU0!sH4HZ!0[p,Q2P!s:&!ua%!|5+[!ud,HE!ud,HF!ud%!sN+\!y3/]Q:q!sA,^!uj1!':O%H\!y,2_Q:u!s[,`!up1\!up&\!xt2aQ:y!s[,b!uT-F!xn0cQ:|!sN,d!sN-\QHE!sN,eQHF!s=&!v#%@!9G@$SHf!&n?+@zQ!&n?-@z!%r8&6J!s3,!sz,gQ:q!s>'SHh!&nG2C!&fd%H!:B$%Hi!&Hz/SHjQ:u!sL,k!&n22Da!s@&l!vB&l!vB2mQ:y!sL,n!&mu/E!0Wn$!vJ0oQ:|!s?'SHp!&m`8!-?]%HqQ2_O2SHr!sn%Hr!sn,sQ1aQ!s?&SHt!sh&FW!s7&u!w$&!sv%V!$qi,Hv!&mQ2!sZ'wQ!&mQ-H!,cU&!zH$!s3'!tO,x!zE$!s>%SHy!&mN8X!t%&z!sM&!0le%H{!#^t/SH|!z]$!sL'}!&mN8Y!ss&~!sM%I!,7D%I0!wY1I1!zu$!sL'!0bY57Z!sp%I!$;C$!wf/I4Q:|Q!s?&SI5!&mN5[!sc&6!sc%I6!sc,7Q1aQ!s?&SI8!s]0\!wJ-I9Q!%:[`fM!0_9/!~J%Q@1eSI:O1SI;Q1IQ!0a]&!sD%SI<fUQ!sE%=!sE$!0aS%!sE'>f]!sE&?!sE$!0aI%!sE'@!#_x'!#^/%!s%5!'\_4!&n51={!%|m33O!&n5&O!'u6'IA!sq4!0]`4!-6I&Eu!sf3!#>q&O3O3SIB!#Z++!%}]3!%}R&7!s<0=@!0$?:!'tX5!sa'>3!sO1!&oO;7Q>!'t46!sn'=C!sn3O4SI!#\6Z!/~0B!-+G%rO2SIDQ6dQ!'/;'O7SI!/u1D!s=9!0[=VDgQ!0[=1I!'Y-I!/{U$!#fG$@`Q9lO3Q6|!-/$-!-4C$DgQ>BO3QID!&%F,SIG!u[D!#nx[!-4/'29O1O2SI!#`AHIH!wP4!,;aZ!vbK!v\,{!vW8:HO3SIJQI!s-$K!#j>+!vZ~Q1CQ5gO2SI!%<u'!'e#/!v$y@`!uu67bO3SIMQIL!&/q7!u[V=]Q!%Qt':H!0W=$IN!y5H!s[%IN!{K%!sl+=]!su'!{v$>B!u+$!sK$!u',!-;D$IOO!'x?o2!+9E=!s%+If7Q2Sf6!#9G'PQHMQ!0WM'IQ!#H&&=QC;!#ND+!#G<'f4O2SIRf!1&--ISQ1IQ>KQ2Sf7!t#+TQ!ss+1`f7!&z#'!sm%!'iF%SI!&z--Q<af<O2!s_+f9!sW,6!-$R%!sT-2\Q=k!t'%1mO2SIV!#g9'IV!u21!sN$Q2=f8f6!#Rp-!s$%!sy%!uD'!%M~2!s+/!#jn'!s+$!'wK?!%Vb,2Sf[!#K`$3HfMfTf!2Nk+fNfUf\f4fSf3fZf2faO?SI!%N|L!,D9-!,AQ~!,AQ~!,AQaO:Q!#g5C>!#g5b:Q!#g5>;!'[g8;!'[gL;!'[g<;!'[g6;!'[g09!#f~MSIY!1m:8O2SIZeQ!s&'7pQGdQGkQGmQHBQ!#\i+!v;'4G!%Mo%:]g03kQSI[!#\&%:]O2SI\!#\&%FD!wu$8SI]!$-EH!#7p8!1ttB!%L:$!,D0R:0Q2\QF[!,CtA!yx>IY!&}m$I^!%9U%Q35!vk%_eQ!s&'!vk,nQHA!vk,4oQ!4W6&!ve%lkSI`QI\Q!vKa!#C2@F!#;=,!1j`'AO2O3SIa!#;ENaQ6e!$1P%G!w>Q2\Q:O!#7;%0!1jY$Ib!tS$SIc!#7n+!%%e%:P!wc,f0!+l}$!wiRZO2SId!1`h-O2SIeeQ!s&'!wi,oQH@!wi4F!wi%Q!wd~!wd?E!wd%!-NCNIf!wdeIb!tI$SIg!wZ,g!wZeId!1^a-O2SIheQ!s&'!wO,pQH?!#4#,nQH!s+$!#i7&HHQHIQHJQHKQHLQHPQHQQHRQHSQHUQHVQHWQHXQ!#cl1H[QH]QH^QH_QH`QHaQHbQHcQHdQ!#^Z4E!1<d%Ii!#^Z+E!#?}&!#^Z$E!1X@&Q6J!s3,!#AT+jQ:q!s>'SIk!#^Z2E!%Pm%Il!#Z4$Il!sh&!sf'mQ:u!sL,n!'Mf5!'GG&I!-v=$SI!8S>$QIp!#Z21qQ:yQ!sL+r!#^e0!'MT&!#Y},sQ:|!s?'SIt!#^e/E!'L8%EG!sV,u!so$!'P^%IvQ!#_7'!+Ns'!s?$w!v{&!-h1&Ix!#^K+@yQ!#^>-!'`,%O2Q@z!vs/yQ:q!'`J'Iz!#^6/C!0BI%C!0BI0SI{Q:u!&p$'I|!#]v/Da!vR%Da!vR2}Q:yQ!'a,&I~!#]^/!%Ss%!vR/J0!vR$!%T4%J1!sV,HrQHq!sN,2Q1aQ!#b:&J3Q1CQF!,jY$!%p\]I;QI<QI=QI>!#[o>!#Zv$IA!#ZB+SJ4!#Z@E5Q=BO4SJ5!#Yw35Q=>!#Ye/!s?-EO!+aY\!1-{BIL!#TT2J6!#QR~!#O@'@g!#X,1IJQILO3SJ7!#TF~!#TF/4kO2SJ!%|\'=TO7SJ9!#TI~!-`i$!uj,MQJ8O3SJ:!#T>n!'by'!#;'F=]!#T0@:H!#T07SJ;!#T+d!#SxAIf5Q2Sf4!#Rq&J<Q!#Sf-=g!#Sf63O2f6O2SJ=!#RI1!+=J%8!#R~-6Q1`QIRf7!#Rw31`f4!#Rt$J>QJ>!#=S'J>!tC1J>!#Bb%5!'e`$!#Rw=J?!#RkP!#R_0!-GH%J@!uB&LO2SJAfLf!,A~+fMfTf3fRf2fYO;!#?0-!s+$!#Ra@!#R1~!#R1~!#R1UIY!0v&8O2SJBeQ!s&'!#A}+qQH>!%\f5!t17!3#y'O!%[x%SJC!#Oa8!s2+!#G=%[!#G=d!/wGB!&_S$!#OHR=qQ2\QFj!#OHA!%N/&!#F1;^!#>W$!#F1'JDeQ!s&&SJE!w51=Q!s80rQH<!#FF2>P!#FFa!0VZ$1!$'4/!0VW'1eQ>N!0VL'!}1%F!$'40!sc'!$$H-JF!#Aq$JF!$$H/!0VC%1!$'42!sU%\QJF!$'43!sU+!$#l&>N!$'41!sH4JF!0V4,Q>N!s:&!#I%OHfQHgQHhQHjQHkQHmQHnQHoQHpQHsQ!#}8$!#},$HvQHxQHyQH|QH}QI1QI2QI4QI5QI7Q!#y,$!#xpc!#Bo/I?Q!#wfF!#v&,!#sxD!#r|D!#piD!#o>~!#o>0!0N=&!#nz6!#j,~!#j,:IPQISQ!#hy35^O2Q!#hh,!#g9rQ!#f_~!#f_~!#f_~!#f_ZIY!0EV8O2SJGeQ!s&'!#73+sQH;!#Z|3?!#Z|~!#Z|4:!#skN:N!#Zfh>O2SJH!#D9+H!#Zfh>!#;[/IeQ!s&'!w9,tQH:!#?+8!%[X$!#>~i!0MXB!%Y\$!#>~R>}Q2\QFy!#gHYI^!0?U-O2SJJeQ!s&&SJK!vD19Q!s80uQH8!vV-}Q!$I&/!#wF,SJ!$B1%JMQ1|!#I?-Q1!4u^+HHg03nE!#?P%!23<%!#?#/!s8%!$Fc'|O2Q!5&H%!t+%N!#?%/!sf,!#?&/!:rA%JN!#?&2!t>-!#?'-!3XH%JN!#?'2!sV-!$F2'|!#?+0!sI6JNp!22v,Q1|!s;%!|X$jQJ!$Ew2J!$Ew,JM!#Ai$!vl+O!#Ai0J!$Ew5J!$I:%JO!#Ai3J!$Ew5!sU%\QJO!#Ai3J!$EU2JM!#Ai1!sH5OQJ!$Ew+JM!s:&1CQIiQIjQIkQImQInQIqQIrQIsQItQIuQ!#`&$!#_o$IxQIyQIzQI{QI|QI}QI~QJ0QJ1QJ2Q!#]0~!#]05!#\u9J5!+ne7=?!#\NK!#[]~!#[],=Q!#[]'!#[OM!#ZS~!#YO$O!t`$!#ZE5!#XV~!#XV$!#XE1!1\V$:!#4R/!#X;,!#Vd]J@Q!#VP$p,1S!#VK~!#VK~!#VK~!#VK:u!#Au9PeQ!s&'!#:2+vQH7!'6u,!#Uu,!s6$!0I~$!#zm'o`!#Um~!#Um-!0N6V\QFj!0N7CO:!'5|1!vlB!05q1O2SJQeQ!s&'!vg,wQH6!#Uk2?H!#UkeR!#;$1!05C'1eQ?F!058'!#;$$R!#Uk1R!#;$5!:{s%JR!#;$3!t:+!#;$-R!#;$%R!#Uk4R!#:^1?F!#Uk2!sH3JR!04x,Q?F!s:&!#Uk~!#Uk~!#Uk~!#Uk~!#Uk}!02A&!#Uk~!#Uke2H!#Uk~!#Uk~!#Uk~!#Uk~!#Uka~!#:t9SeQ!s&'!#73+xQH5!#QX9R!#QXm!0-jB!%li$!#QXR?[Q2\QG:!#QX\!/;>,O2SJTeQ!s&&SJU!vD14Q!s80yQH3!#:c2@~!#:ce!#QO1Q7!#QN,@|!/:j'!#:c$V!#:c1!#QL6!,%1%JV!#:c4!#QK6!$J&%J!2FJ47!#Q#2@!#QJ1!sH5JV!/:R,Q@!#QH$VQ!#:c~!#:c~!#:c~!#:c~!#:c}!/7s&!#:c~!#:cfj!#:c~!#:c~!#:c~!#:c~!#:c`!/0U7O2SJWeQ!s&'!#73+zQH2!#:c9SQ31QADQ!$My'ADO!%U'&G!wh%8!#:w^!/4XB!%ht$!#:wRABQ2\QGN!#:w]!/,\+O2SJXeQ!s&&SJY!vX11Q!s80{QH0!#:w2AJ!#:weT!#:w2T!#:w+AH!/,0'!#:w$!%%W1!sc'!#:w/!%%W%J!%%W4!t:+!#:w-!%%W%J!%%W4!sU+!#:U&AH!#:w2!sH3JZ!/+p,QAH!s:&!#:w~!#:w~!#:w~!#:w~!#:w~W!#}I~!#}IlV!#:w~!#:w~!#:w~!#:w~!#:wa>!#:w9[eQ!s&'!#73+|QG~!#:w9T!#N\m!-~bB!%aO$!#:cS]Q2\QG]!#y6]V!#N\/\eQ!s&&SJ]!vD1}QJ]QA_!s8%!-zSPg041:SJ^!tT&IY!%EE&lQHCO3SJ_O3SJ`eQJ`Q6UQ6Y!%EY$JaQJ_O2Q1JQJag042@SJbQ2pg043GSJc!xL$!s%sBAO1SJdO1!s$WSJeQ6hQ5OQ5p!s/?8y!s/@QQ5p!$jN2SJ!,TB$?QBEO1Q7YQBE!3W#,Jg!sD6^!$kx%!s<1`!s<1!s`8i!sJFp!t+8s!s`FP!sJE94!sJF;!sJFC!%1e$!s<&!%ZjEJhg044YSJiQ2tQBGQCn!$ox%5O!$qXY;!s@'!$qX7!<[V&!s{&f!s=/!s_-!$qX=!4d-'!$qX4!sl/!$qX'!s;-!$sG%!$qX>O2QGaO5O7Q!}^%jdQJjg045ep,2fxQ2pQJcQJeQJfQJh!vP&G!%Zl$!vR]<!vR@=!vR9=!vR;FR!v95=!v97=!v91;!v9ASJkQ7|!$tl$Q2t!4>o%>Q2vg047!3aW$wO1SJlQ5O!{a$5!#IZ$!s4,!%Q\&!s9'Z!sB,30!sP/31!s402!s403!s404!s405!s4,p!s/&9=!s8'4Q9CQB;O2SJm!s:&B!zm$BEg0489Q2jg049AQ9;!sM$O2SJn!t',8:!t9/8;!s40<!s40=!s4+!t/'!s/,8^!s84P!s8'?!s8'`!s8'!u3'B@!sA'o!t6-H!tD0I!s40J!s40KO1Q5Q!~v%3!s$aSJoQ5Og04:ISJpg04;OSJq!4$F+Jm!-v?$JpQ!s=%!4&A$Jn!s=3!4+9$4Q94!w5%!sE1!40A%4Q8s!sE7!4-H%4Q8i!sE8KQ35!-x1%QQJ!#9Y1SJrQJ!,_i&!,`N'!,`='!,`+'!,_s'!,_b'!,_Q'!,_@'!,_/'!,^v'!,^e'ClQ!,^n12}QBY!ty%!s=0!#Rm%!sB8~!s=830!s=9!sk932!s=93!s=94!s=95!s=86!uJ986!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=%!,fq:!s$c!t>$sQCt!s/&8\!s/'[!s/'d!s/'l!s/'v!s/'{!s/&90!s/'7!s/'?!s/&D:!s/'=!s/'@!s/'C!s/'G!s/'JQ5QQCs!#3Q2s!u1;!%x8$CsO2SJtQ!,[S$!tL%8\!vk%!s=07!s=90!s=8!4=6$!s=5v!s=9l!s=9d!s=9[!s=&QQJt!#8~4QJs!uT&GdQBEO2SJuQ6o!s4%QG|Q9C!sz&!s=/{!4:V+!sB4zQ9;!s=6y!sY>xQ94!s=6w!sY>v!/4F'!s=0u!sY>tQ8s!s=6sQ8p!s=6r!sp>qQ8i!s=6p!sY>oQ8`!s=6nQ8^!s=6l!sp/QQJu!#>#E9SJvQAb!#S7&UQ6mg04<USJwQ6Y!/IG$2SJxQ6oQ!s9,Q!s[$O4SJy!#Qg%xg04=^!#GC+6h!#GF%!#Jv4Jk!#H1%SJzQ!/JS&8QJyO3dQ6ig04>_SJ{Q16!1L1$!:dx$1!/:l$6f2O1f1f0!/P_'6sf3!6If$sf3f!4$~$J|!#]S%!sI+!1Oq$!s/$0O2!sc&6f3O1!sA$!#^'%SJ}QJ|!sB&4O1!t$$!sB&g04?=!6G<%3f0n20!&+>&12!s-%0i3q2b!'X+$qi3r2b1!s2$r!s+$JSJ~Q!uM4J}pB113q!s+$r!s+$JSK0f0Q1<Q2uQ1SQ2tO1SK!'@;&2tO!%+%'s!sK%!uO$Q1<QK!ut$d!&S?$3=f6f5!=<x$Q:?QJaQJ_!s+$!#W?&!%B/$A!%B/b=Q!#L%>>!#L%8>!#OUL>!#OU<>!#LB6>!#LB0<Q!%B/MK2f0O3i3s1l!w{$sf1QJb!{=7zO7f0O6ONQ!4e2,g04?aSK3QK2g04@fQJvO1SK4!zm%IQ16Q15O1SK5Q!'m_%4AjSK6f0g04C1g04D9QBGg04EAO2QK4O2O2Q8yO3SK7!xd$=Q1K!:/O%K8!/Mi%C!{\%!#ek+3!:2G$4FDSK9!&3B%?QK2QJvO4!4f~:!57T%7!57T3!/Dj$!uH$GH!uH&:O2O1g04HJSK;QK2!s_$g04IQ!sG&<O!4gn$O!u9$O!$tq$0O!5+%0K3!zB&B!zBc>!zB@?!zB9?!zBM?!zB=?!zB7?!zB1=!zBP=Q!yH,K5Q!xh+!x_+D!x_8Q!xZ+@QK=!xZ@!::L%7@!xZ:=Q!xP%QK;QK=!sy&!xA9Q!4mqEC!t=&A!4mq6z!s%2!sO&!4mt,>!#7W$SQ7PO1SK>!4{761`QGf!w@%!%%h$3QFm!sO,Gg!sB,3QF~!s@-h!s@/G!t'%1Q2=QGi!s@0Q!sZ-j!s@/!4oQ5Cf!4oQ4!{Y2D!{Yc@!{Y@A!{Y9A!{YMA!{Y=A!{Y7A!{Y1?!{YP?!{YCF!{YBBQK?!{Y@!;u=%7B!{Y:?!{Y/?!sy&!{Y3!x00E!x0cA!x0@B!x09B!x0MB!x0=B!x07B!x01@!x0P@QK4f1!x051K!#Bt$!x6&G!x6BCQK@!x6@!5Eq%7!5Eq11!x6'@!x6/@!sy&!x61!#4aF!:@3%7E!#4aJ!:@6/7B!~x$!#4Y;!xS+!5Ds$KA!tv$!#4h7!xg+!sQ&B!sQ,!#4w0!x{B!5FC'O2SKC!sk/!#5J-!y7+!t<&D!sO0!#5Y,!yK+!sO&E!sO/!#5h5!:Br6!|X+G!|XcC!|X7KA!{^+K!-9y&K!sP'KD!s/'E!sm,B!{XNQK4f3!{U86!{U-J!{UBF!ux&H!uxcD!ux7!y}+E!#3R8E!#3RLE!#3R<E!#3R6E!#3R0C!#3ROF!~`@!<%+%7!<%+14!~`'F!~`/F!sP%!~`3!w|57!w|-K!w|B!#MQ&I!w|cE!w|@F!w|9F!w|MF!w|=F!w|7F!w|1D!w|PG!w|@!5R?%7!5R?15!w|'G!w|/G!sP%!w|0!#7\F!:Du%7I!#7\J!:Dx/7F!#7\IHO1O1!tq$!#7Y@!sN2!#7VO!5RM,!sh/!#7S7!t64!#7P7!sL4!#7M5!:GM6!|729!|7-M!|7BJ!|7&L!|7cH!|7@I!|79I!|7MI!|7=I!|77I!|71G!|7PH!|7@!<2_%7!<2_18!|7'H!|7/H!sP%!|71!wH/K!wH&M!wHcI!wH@J!wH9J!wHMJ!wH=J!wH7J!wH1H!wHPI!wH@!5\%%7!5\%19!wH'I!wH/I!sP%!wH-!#4WF!:G&%7M!#4WJ!:G,/7J!#4WI!=?+$KJ!tr$!#4Z@!sQ&K!sQ,!#4]OL!x,,SKL!sk/!#4`7!t<&M!sO0!#4c6!sO&N!sO/!#4f5!:Ii6!{j+M!{j&O!{jcK!{j7KJ!#E=+!sG'KL!s/'M!s/'N!sm,J!#E=N!zg?!<:i%7!<:i1<!zg&!ul%P!ulcL!ul7!yy+M!~X9M!~XMM!~X=M!~X7M!~X1K!~XPO!}r/O!v[%!}r0!w09!89-%7!89-$SKP!w3+=Q1S!$4d$KQ!}q9!89</7L!}q4!vv9!5dS%SKR!uj%!}q>!=B$$KS!sO0!}qMN!}q/T!sk/!}q+5eQ2j!}w0!tB&U!sU,!}y<!sQ&V!t$/!w4%SKW!'$P+!w?-!v}3!{2+Q!{2c!}E+!-bH%QK!si'KT!s/'U!s/'V!s^,L!y{PXQJl!y{+X!xr%Jr!y{D!6wH%7!6wH$SKY!u|+>Q!ys;!6wN/!v}$3SKZ!yvF!5jA$2!wg%2O2SK[!yv;!sQ$!sO-\!yvQOO!#FH/!sk&]!yvA!tB1O2SK^!yv;!tm3_!w/+!#En$ef0O1QKW!5eZ/!wI:!:RE%7!:RE1?!wF<!:RH/!tP$3!%eR&!wGBP!wG,O!~<?P!uU'O!~9UP!wA1O!~6E!t<2!~3<!td4!w8'012:!+aR,!3=p%!~;/!{=AKZQ1UQ!zK'!z&'!yE'!xt'!xS-QJ~Q!#{w'xQK!'~>&2w!#{o2x!#{o+QO!#{o-!#LK&L!sM$wQ1Qg04JT!s4%O2dO3QKQO!2td$=QKQQ1=!yW;!8A'%7!8A'$SK`!uc+Af0!yY9!8A0/7P!yY%U!yUCR!yU,Q!yU?R!wo'Q!yUCCM!su0SKa!y??!s~/SKb!}1%c!yE;!tT1SKd!x,+i3t1bpB013tf1Q2xf0!yF2!v{-!<Q>%7!<Q>1@!#G\;!<QA/!zi$!vyGQ!vy,P!vy?Q!uK'P!vyC@{!su1!vv5!1GR%!}'A!t?4!{h&7UQ7VQKcQ7V!vY;!;N_%7!;N_1B!vY<!;Nb/!w}$!vYGS!vY,R!vY?S!u@'RO!#5'SS!#5'0!sh'G>f0!vW;!t=4!#4\+3sf0!wS&KbO2SKeg04K7QK!6bm$!#4h/!~'-!vV,!|5%Ke!#4G%!{@,g04LSQ1CQ1=Q1S!#z^$!#5n+!+JY%=!$3o&SO!'NXH!$mBE7bQ6!&[}%!5%1I!tY$!$l1&!&l,$!5%6+!$dO28!#wB&>!0X|$!#5l$1U!#5l=X!z<&V!z<1D!z<<V!z<0SO2O3!wm&!z;>UO1O1SKf!y-%TO2SKg!zA=U!y&'T!zAUU!zA1T!~53!#6#-!t64!z`8!sL4!z`-tf1QK>!#5o>!73[%7!73[1C!v~<!73^/!{|$!#KZFT!~<,S!~<?T!uC'S!vyUT!vy1S!vy?!t64!vy8!sL4!#64%!||+!s%%!'Ib3!%]K$Bf1Q==!%]+,!}7I>C!&f6/uQ>B!1v~+!$wIK!tl,!}T-1`!+g1$O!&]f$w!s2$!}b&p!$vK,!5om$V!x,,W!|-%h!xI,O!,dW1!t3&!#\<0Kfp!zV'QKg!~O&C!y<=!=[r$Ki!x/%UO2Q!#H><!;_w%7!;_w$SKj!zz+F!zz<!;_}/7UO2O3SKk!z}+!$B~%!zW8!ux&l!tu%2O2SKm!z]QW!z],SKn!sn-o!zc;!tB&p!sR-q!zi;!sR&r!sR-s!#H&21!wg5i!v#'2SKt!#3->!8V[%7!8V[1E!w2<!8V^/!xr$!#3-,Kt!w0=V!}''U!~aUV!~a1U!~a?!t64!vv8!sL4!#=8'M0!#f&C!:gk%7!:gk7!vS7!:gn/!x6$!#f&FX!tr'W!tr$!vx<!sN2!vxPX!vx1W!vx?!t64!vx8!sL42!#es4!:jC1fFQAd!#B70!~UA!~;-!{b5h!w&'!vQ+!~1'!}I'!|}'!|Y-!tm$!>Hs5FO4SKu!u,&ZfFO2SKvO2f0QAdQKuQKvQ!0s@,fF!0q^$Kw!=w?:F!0qX$Kx!0qX$Ky!sD3{O2SKz!0qU$K{!sD3_O2SK|Q1SQ6@O1SK}O3SK~!sL222O2SL0!0qx$L1!sD3IO2SL2!sj$GO1SL3O3SL4!sL3OO2SL5Q!v-,O1O3SL6!sK0<O2SL7!0r@$L8O2SL9O2SL:O2SL;O2SL!sG$=O2!#DA&K!ve$!=zY%!#Sl%f0!vK-!#@m$p+07>QKwf>Q1sQ6UQ5pQK6Q1sQ5OQK5Q1_!s/&2F!s8'!>Xz'NO!>\r$!s?4t!s?;q!s?12O!s/'IQ5QQK5!#`r2SL!5L:%O6!xt$yQL=!uW3w!uW2x!uQ/:QKxf>Q1w!uQ-wQ!s|2{QL<!s|3{!s|2~!s|/6QKzf>Q1{!s|-{!s|3~QL;g04MJSL!#Wa$|!#d}/Z!#d}b!#dP%!}L1Kh!#ow+l!s/'n!s/'p!s/'r!sm,U!#e4NL@g04MhSLAQJo!|2$!#eA$}fBQ1_!#Mp%=QK}O2SLBO6QK~!#ZW&}!vm/K}!vm'QLBQ3Df0O6i3u1!1:i$uQAdQL1QL:!w\222!w\128!w\/2QL0f>Q22!w\,22!w\2L4QL9Q!wW%!}P%:2QL@Q!uG%2!6_M$1QL3fBQ2I!uG+L3O2SLCO6QL4!tb&L3!tX/L3!uG,CQ3@f0O6!uB-6QL8!tD'5!tD4!#`U$1!~`0fBQ2O!tN+!~z02SLDO6QL6!v<'!sC-Q!~I2!#3W+!tl'DQ!><q$OO2!ts-!w-2<!w-2D!w--6mQL7f>Q2<!w--<!w--!'d20QKueg04Nl!t%$!#8&%QL>g04P1!s5$O1f>!sq&8yO2SLEQLE!'g]$O4i3v3Hms!tu$v!#ah$!s2:!s80i3w4__r!'i2$w!u2$vi3x4Hinv!s4$x!,:0$n211100001012!$aI%!sF$=i3y3Hf!$a5$y!sSEz2HR!s2$z!sRC!#<w%!sL&0!sL-!sO%i3{1!'k-${i3|5Hacc!uu%|i3}4Hac!uK%}i3~4Hso!'kA$~i403HfbpB2140i413Hv!s3%1i425Hpin!sk$42i434Hsc1!s4$3i444Hsc0!s4$!$%tG!6yr%7!6yrG7!6yr/7!6yr&76p+07!6yr87!6yr3ei453Hzx!tr$5i463_H4pB0146i473AS6!s3$7!vq+0!wk:483_H!{/$48!sSE93_H!tR$49!sSE:3_H1!sS$:!xH7!sS1;3_H!s3$4;!sSE<3AS!t$%<!sSE=2_H!sR$=!sR?2!sR$>2Z!xe%>i4?2C!s2%?i4@3Z9!~u$4@i4A3Z5!s3%Ai4B3Z!4]X$4Bi4C3Z!%Fm$4Ci4D3Z!#SU$4Di4E3Z!2&e$4E!t-'F3C!4]`$4F!t5'G3Hol!tz$Gi4H3Hao!s3$H!w2EI4Eout!sT$I!sTEJ3Ein!sS$J!v^EK2Lh!sR$K!sREL2Lp!sR$L!sREM2Lw!sR$M!w^EN3HC'!sS$N!s+$6!uZCp!{7Hp!{01!ty<O3Zs!tM%O!sSCp!{VHp!{OHp!ztH!sL%i4P4Hsc!tt%P!sZ'1!sZBQ4HRZ!sZ%Q!yMER3HB!sS%R!t/Ci4S3A!{X&Si4T3A0!s3%Ti4U3A0!#6i$Ui4V3MZm!s3$Vi4W1T!s1$Wi4X4Wlb!#7E$Xi4Y3Ww!s3%Yi4Z3US!|G%Z!#7CE5!$^g%5!=T~G5B!#7C-5?!#7C%5Ap+05@!#7C75!=U%3ei4[3L5!#7%$[i4\4L13!s4%\!vW+!w+<]3L88!sS$]!w+?!sS%^4L14!#8G$^!{-E_4L12!t&%_!t&E`3L8!s3$4`!sSEa4L20!t%%a!sTEb2L!t$%b!u'Ec4L11!#9k$c!t$Ed4L12!t&%d!sTEe4L18!v]%e!sTEf2L!uX%f!u+Eg4L16!tV%g!t$Eh3L9!y7%h!sSEi4L17!sT%i!sTEj4L15!v]%j!sTEk4L10!v/%k!sTEl3L6!sS%l!sSEm3L7!tV%m!sSEn3L3!sS%n!sSEo3L2!tU%o!sSEp3L1!v[%p!sSEq3L4!xa%q!sSEr3L4!x`%r!sS?!#5u$s2G!uV%si4t2G!#@\$t!yn+0!s^8!#<J$9i4u3SST!s3$u!zIEv3SPB!sS$v!sSC!sL$!#:\~!#:\/!tm%w3SSS!sS$w!sSEx3RTC!sS$x!sS?213=!#8jE3!$kC%3!726G3!726/3!726&3Bp+03!72683!7263e!x1'y2A!zE%y!xc?!ul%z2A5!sR$z!sRC!x/20!x/~!x/+{2A!z}%{!sRE|2A!|1%|!x,f2!7`%%2!7`%G2!7`%/2!7`%&2ep+02!7`%82!7`%3ei4}3HHIpB214}i4~3Hfl!s3$~i503HKFpB2150i513HINpB0151i524HOU!}g$52!x]D535Hstrm!sU$3!vrD543H!~>%54!sSE53HHD!sS$5!sSE63HPV!sS$6!sSE72HW!sR$7!sRE82H!~Q$58!sRE93Hsp!sS$9!yJCi5:2H!~}$5:i5;4HGR!vd%;i5<2MF!s2$!#PAD5=3_H!}S$5!{eE5>3_H!}T$5>!|`H!viD!y7C!sl$!#LJR!z'<?2Zs!u4$?!sxH!#LI~!#LI88i5@2MP!tr$@!wUEA2M!yq%A!tRH9!sLH!#;Y~!#;Y45B3Hsc!u;$B!sS'!#?0;5C4El!6E^$5Ci5D3Eh!s3%D!xjEE3Ew!sS%E!sS=i5F3HS3!sM$Fi5G3HRZ!s3$G!t/EH2H!#4H$!#Wi'10!u>;I3Hto!sS$Ii5J3Hav!s3$Ji5K3Hti!s3$Ki5L3Hnl!s3$Li5M3Hn!s@%Mi5N2H!sY%Ni5O2H!sK%Oi5P3P!#J0$5Pi5Q3P!#DZ$5Qi5R3P!2j0$5Ri5S2P2!s2$Si5T3P18!s3$T!u[EU3P!$/R$5U!wt?!sS%V3P2!vj%V!sSEW3P2!#3a$W!sSEX3P27!sS$X!yxEY2P9!sR$Y!t#EZ3P21!sS$Z!t#E[3P1!t$%[!sSE\3P2!w:%\!sSE]4HSPL!sT$]i5^3HA!#7v$^i5_3HDI!s3$_i5`1!xt%`i5a3len!s3$ai5b1Y!s1$!$Hk$Ii5c2m!uM%ci5d4reg!{q%do").
Qed.

End Walk.
End FXG.
