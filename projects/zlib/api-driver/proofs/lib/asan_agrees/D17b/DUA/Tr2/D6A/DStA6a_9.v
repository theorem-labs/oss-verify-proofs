(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                          (claim                     the              re-proof row; planner               's OK,
             ): the     /      DONOR route. Donor                                                                   
   (0 replay lines; its 87 statement sentences equal        's, replay filtered; AddrA 7817ecab in both),          
   port_r4 +           , retarget_r5 (no literal changed). BYTECMP: deflate_stored ASan 6300 / 6300 RELOC-UB.
   RETARGET (one value): FRi is r2 DeflKitF6a's image range, rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
   (11-15: 65536        ). The other decimal 65536s are numeric bounds.
       edits, proof only (every donor statement kept), as in DStA6a_2           text-local LiaFastL (    );
              's keep_arith fix (11-15 tactics as fallback); the open-assert split of rb1A's two symexF runs (symexF_open
   and its closers, copied word for word from DStA6a_2). 22.3 -> 9.3 s u, slowest sentence 8.87 -> 1.52 s u. *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the inline read_buf after its copy: the wrap test and the checksum call (rb1A: +0x6c8 -> adler32 / crc32), and (in DStA6a_B / C / D) the three tails to +0x19c that store adler (after a checksum), next_in += n, total_in += n, then next_out += len, avail_out -= len, total_out += len (rbt0A from +0x6c8 when wrap = 0; rbt1A from adler32's return +0x734 or crc32's +0x768). U: ReadBuf6u.rb_c / rb_d and DeflStored6u_2.b7_blk. Kit: DStA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_9 () := KReplay.lz_vm "#%;,C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DStA6a_1?DSTORED_FRAME6a!t'p<!t',!t$i:!u~&A6a4AF!t|r4SPLAC>!sxm93FXG4Walk3RBR!zf25Logic3and!{%4!sA%2eq00C8!zyUPropExec4getrK!|OD!}d>1Z!}]/!tj-4True01C9!tlT2E1:SymEx2Expr2zw!sjY8DSLayout6p_strmC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!sC=sub!u0ZZ!u0'zp_out!t1<6of_natC!#55;lengthC!#53q:cs_out_rev!t%s7ds!wsA2lt!zK@1!|79or00!tzwwrap!tz>e!tBs8cs_adler!~n:x00I!z2U4LibA5ExecF7mstepsF!#:3h6Segs6a8s6a_segs!#4Z_mkst!tcn7s6a_rom!#7ux6rb1_pc!t'~ra!#@e;4bool00!#4+X9!#6z$Tac6reg_inK!t5<list!#8M3!sF31K!tuA2!tuY7BitsLib2BR!#AuqF!#8\=mul!~1s>ds_lit_bufsize!uCrRZ!t~s9ds_window!#6Ovp!#9Kyhead!v$x_!w{$!t$r<ds_hash!t'%!|-`6BR_out!#Aza;dsl_scalars!sqb:dsl_arrays!vUf9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#Kv7notK!#SwB2!v2`5cell!xUc8p!#4u%!t{<3na!#:}>!sE$1!{&f6ZIface7arr_len!sxrget!#MWdprev!slehead!#M%a;z!#47c!sq'9zsl_inpu!#E+g<DeflBlkApi6a:zsl_outA!#V~h!#=f+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_facts!#=\scs_avail!#<o]!zk'5zp_in!#P]v!{hl!vt,5dsh_K!szq9dsh_flush!#a\q6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!zj&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#?C^!{J'8z!#@3&!#f2fRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#Ex75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje1C!#nx?7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#N#_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!vLY!#t],6szwrap!#C/r;!#Dy'in!#b|<ltb!tGsCds!#UH-_!#c%j7TrApi6a6ubt_S8!#EVqUBT_!#fD<6modulo!#A$Y@DeflSlow6_1_free6wf_wsz!suolbs!v0q8!#\4$_iI!#}B<0C4!vO&9micromega;ZifyClasses;rew_iff_rev!#<F2Peano2lt!siB5mkrelI!#YH?0!w~34Znat5Nat2Z6inj_lt!$#W72eq01I!tN5:ZM!tY,!sw$!vl$!$24=!#nv$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#t9A1!sxA=!sx0C!xo<4find!$&s;3fs!$'8,5Lists7ListDef3nth!x;=prod!#w|W!#3n'!#Z;%_free3ZRFK!t:A1!u;=snd!#B\@;bv_unsigned!#4zqapart_ij!#=CYFillWinMem5!sp$!vok:zr_!#TQ%!#fAl3arr!v]g4DS6a9ds6a!$0-$!syqwrap!#fWfnext!#]}u:cs!t%+!tta<zsl_total!tuv;cs!t&,!tvf!ui$!#bYd=zsl!#cNk=!v_,out!#eHv!t',!txa9zsl!$HM$!sogadler!#W476eq_ind!$51^3rdn!#vqC1!$N`:?!s<26BvBase=Z_to_le_bytes!#Gs;7add_0_r!#K\<eqb!sC<8eqb_spec!#;<;7reflec!#@T8!#Cb:2!#?jC5Psatz06!sOK4!#A/=3Pol!$FbA3!t6K2!u\N1!#Ex?3!sD@2!#ExE8!#CsD2!#CsH1!t<F6!t<E3!t<I3!spE4!t_F5!sJF3K!#CP96Forall02I!#YvX!#VP$8sidecond!$<{Z!sn+c_deno!#5jY!$=i+3mkE!#DC<app!t/c6NoVa!$'bZ!sm,2F!$@Lc3F0'K!x'i5!snY!#\E,4expr0:!snj3!snj2!snj1!w-j1K!$bc?5Instr;branch_!sXZ2!#L;g!#bQ$Sym6sh0_rd!#4`D7C!w2c2ed!#>ARbytes_le_to_Z!|_c=symex_read_le!#AB78!#AB$!#?4=9mod_small!#7DE7!#^+75False00!#7aB1!#6q_9scs!#6rh=!t^%_of_rev!#^:73and!t~[!t7,7pins_okI!~4i!#`W>9is_nonneg!#Y=59SatDivModCZ_div!sP&!sWJmod!sW2!yb;>pow_pos!sNC:pow!sJ'!};dvv!wmc8vb_go!#;ke8f!soj7rg!so$!#@z_6!#Y2$!#xhW!sl51!#Kw<div_mo!#m5<=mod!y,$boun!sMBneg!sM25!zP$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Lz;:comparison!|l5!uW,!sL%e!#K9J5!sOK7!#:DD5!#62_7flat_ok!sk`6sok!sj\!|'-!{:&!|'W!$d>,6acc!#ZmX!sk-<rng_acc_litZ!$aIx4FRzd!$tHyFRz!u'|s!#Aq6!#S7:3!uW|!#6AY7!z,%F7accs!zs\!sl'8run_acc!$1lh!$zR'dsCA!|\c;entry!#_5^!u['<symexF!#r-%!#3/^9sym!%&>%1!#:X`s!uT$!$pIW!t]8!#UC`3run!%+^=N00!#qp@5bv_eq!#7o`regs!#7od_reg!#@'dchang!$^@Z!sn-sr_pi!$aTZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#LM^!v-+_log!zNA4BvWf!$'y9x!#zB3!#PW+tra!wtb6s!$^=]!yP,:!$u^$_sub".
Local Open Scope Z_scope.
(* class A of the lead's global-redefinition        (               ,                             ): text-local *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
(*      step 3, text-local (              r2 port, as in DStA6a_2) *)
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

(*            's speed fix (    , proof only; relayed by                ): keep only the Z-arithmetic facts before a
   whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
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
(* what run_gen / b2a_runA apply to the goals a run leaves over (the open split's ob_* sentences end with it) *)
Local Ltac ob_side := side_closer; try solve [spill_rd]; try u64_side.
(* the three classes still over 2 s as one sentence, CUT into their parts: `j: ob_X_cut.` leaves the class's K parts
   as goals j .. j + K - 1 (ob_X = ob_X_cut; ob_X_one part by part, word for word), then `j-(j+c-1): ob_X_one.` in
   chunks (K counted once by a        one idtac per part) *)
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

(* the registers the read_buf tails read (zlib 1.4): s6 = strm, s3 = len, s5 = len (zero-extended), s1 = strm's shadow
   byte, s0 = next_out at the copy; and the loop's s11 / s9 / s7 / s10 / s2 *)
Definition RBR (R : bvmap 5 word) (len : Z) : Prop :=
  getr R 22 = zw strm /\ getr R 19 = zw len /\ getr R 21 = zw len /\ getr R 9 = zw (strm / 2 ^ 3 + 2147450880)
  /\ getr R 27 = zw S /\ getr R 25 = zw 2147450880 /\ getr R 23 = zw (S / 2 ^ 3 + 2147450880)
  /\ getr R 26 = zw (S + 5928) /\ getr R 18 = zw len /\ getr R 2 = zw SP.

Definition rb_tower (B : word -> option byte) (Y : deflate_state) (len : Z) : word -> option byte :=
  let st := ds_strm Y in
  let olen := Z.of_nat (length (cs_out_rev st)) in
  wbytes (wbytes (wbytes (wbytes (wbytes B (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in st + len))))
                                  (zw (strm + 16)) (Z_to_le_bytes 8 (cs_total_in st + len)))
                          (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)))
                  (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out st - len)))
          (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out st + len)).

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

(** * zlib 1.4: +0x6c8: s = strm->state, wrap = s->wrap; wrap 1: s8 = &strm->adler, s4 = its shadow,
    adler32(strm->adler, next_out (s0), n (s3)), ret +0x734; wrap 2: crc32(...), ret +0x778. The reads and directions
    are 1.3.1's *)
Definition rb1_pc (w : Z) : word :=
  if w =? 2 then ((waddr! AddrA.f_crc32) : word) else ((waddr! AddrA.f_adler32) : word).
Definition rb1_ra (w : Z) : word :=
  if w =? 2 then ((waddr! (AddrA.f_deflate_stored + 0x778)) : word) else ((waddr! (AddrA.f_deflate_stored + 0x734)) : word).

Lemma rb1A : forall regs m1 m Y len,
  DI m1 m Y -> AF m -> SPLA m -> RBR regs len ->
  getr regs 8 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm Y)))) ->
  0 < len < 65536 -> (ds_wrap Y = 1 \/ ds_wrap Y = 2) -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x6c8)) : word) m s6a_rom)
           (mkst R (rb1_pc (ds_wrap Y)) m s6a_rom)
    /\ getr R 10 = zw (cs_adler (ds_strm Y)) /\ getr R 11 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm Y))))
    /\ getr R 12 = zw len /\ getr R 1 = rb1_ra (ds_wrap Y)
    /\ getr R 24 = zw (strm + 96) /\ getr R 20 = zw ((strm + 96) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 20; 24]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DStA6a_9 ()) [] "#;k|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007=S1Eg008ZS1Ff3f2f1O<g00:4S1G!s]:Q1EQ1Ff3O8g00;HS1H!sO%!sF$5flush!sN$f4O5g00<Zf7f3O2g00>4S1Ig00>OS1J!uX%>iS1Kf8g00?jS1LQ!vb$@MS1M!vP$1Q!vx%NO1S1OO1S1Pg00@kS1QO3S1R!s}$AGS1Sg00BKS1Tp,1p!vG%UO3Q1IQ!t8$Q1Kf8Q!t-$Q1M!s~$1Q!wO%VO1S1WO1S1XQ!s|%YO2Q1Sf4O1!shA2!tk&ZO1S1[O1!se&\!seG!tD$]!sX&^!sX$g00CQS1_g00CnS1`Q!uC'g00DKS1aQ!v3&!y]&b!tV'!s6&cO2S1dO2S1e!sP'!s%M1!s%O!t?&fO1S1gO1S1hO1S1iO1!s$3S1jO1S1k!s@5!sJ/l!s,%mO2S1nO1S1o!x$D2!tV/pO1S1qO1S1r!wK+s!vq$p,1S!x4F!sg$tO1S1uO1S1v!sj&w!sj$Q1mO1S1x!slA!z_$y!tM+z!sa&_Q1`p,1SQ!w_%{Q!u\%|O1S1}!sx>2Q!uG%~!sx'20!sx'!su%M!x&1!s++2Q1yO1S21O1S22O1S23!w502S24O1S25!tKAVO1S26!tK+7!{90!sZ4b!sM&8!{-'DhS29!#33%!zH5ZO1S2:O1S2;O1S2<O1S2=!x9$2>O2S2?O1S2@O3O2!s$1!tH,9!t|-8O1S2A!tP&B!vD'g00EES2Cp,2z!|Q%FKS2Dg00FkS2EQ1Cg00GKS2Fg00HfS2Gf6!v?%!s&&3Q1Ig00J>S2Hg00JZS2If6O2Q2Hf6!|nF!uQ$J!uL%K!{R+2L!s,%MO1S2NO1S2OO2O2g00K8S2P!uX$Cg00KRS2Qf8O1!t8$3!w>+CQ!s='bO3O2!tr%LjS2RQ2Ig00MFS2SQ2Gf9!t6%T!u#$Q2TQ1aQ!#38%!th$UO2S2V!tJ&N_S2WQ1>!s%$Ig00O9S2Xg00PAS2Yp,3RNGg00QUS2Zp,2fxf>!wG$<!u~41!zF-1!s;1!s5%WO1S2[!zQ/S2\!s5/!s;'!#5r%2^f<g00RVS2_O5Q!tN'0g00SiS2`Q2Qf;O1O1f<Q2_O5O4!{=00!y?-Z!{5+aO2S2bQ1SQ!vK%;!tE&3!sb<N!sb+cO2S2d!~;&!yv+Q2DQ!yl$Q2F!sx,!yb/!s~9t!s~+eO2S2fQ1Sf:!sX@3!sX+gO2S2hg00UFS2i!v#+!sb>2!t?$S2jO1S2k!sm&l!#4Y+!#9f%!xD,!sP%m!wX%nO2S2oO1S2pO3S2q!t5;2:!tq+r!#5],Q2o!#5\$2s!#5\$2!tZ$uO3S2vQ16Q15O1S2wQ1Jg00VcS2xg00WCS2y!x]$XJS2zQ2wQ2gQ!s/&a!s/'c!s/'e!s/'r!s/'lg00XjS2{Q2wO1O3!s$,S2|!{d$YJS2}O3S2~!uE,2f1O2S30Q1Kf@f1O2O3!#BP$i201rpB1120!#4K0i211RpB0121O2!sR%!s+5f0!t1,:Q1RO2Q!#@53;Q!#?g&7!x;4;Q!#?D&!sB8^O2Q!#<'3;Q!#;S>;Q!#;,$x!s>5zO2Q!#:C3;Q20O2Q!#963;Q!#8s&7!#8s0;Q28O2Q!#7v8!sg-<!um+8!ts4<!um+!sB8!um8<!um@<!um:<!um:<!um:<!um+8!um1<!um;!sI,=Q!#:M+!#3P<:!#3P42HQ2If:!#:&$:Q!#99$Q!#94&Q2Qf<!#9/8<!#9/-Q2RQ2I!#5X%!#<m$31!#8}$31Q!#8j$Q!#8e,Q2XQ!#8[&!#7-'BQ2^f@Q!#7B0Q!#7=$?O1O1!sC&!#7=-!#6x-?!#6x4!#6[D?!#6[:!#6>$>!s;2hQ!#5t$?!t8,!#4k$2vQ2wQ!~U+!~L%D!~L/!~G7!~BO>!{;+!#7{4?!{;+;!sB7!{;8?!{;@?!{;:?!{;:?!{;:?!{;+;!{;1?!{;=!se-@!uO+<!tq4@!uO:@!uO@@!uO:@!uO:@!uO:@!uO+<!uO1@!uO9!sG,A!}bH>!}b;>!}b%>!}b7@!}b9@!}b<A!}b%2!}b&2!}bKFQ2^fD!}b9C!}b$D!}b@C!}bWC!}bAB!}b:C!}bHH!}boB!zu+>!z?4C!zu:C!zu@C!zu:C!zu:C!zu:C!zu+?!zu1C!zu;!sc-D!u1:D!u1@D!u1:D!u1:D!u1:D!u1+@!u11D!u17!sE,E!|~HB!|~;B!|~%B!|~7D!|~9D!|~<E!|~%3!|~&3!|~KJQ2^fH!|~9G!|~$H!|~@G!|~WG!|~AF!|~:G!|~HL!|~oF!zW:G!zW@G!zW:G!zW:G!zW:G!zW+C!zW1G!zW9!sa-H!to@H!to:H!to:H!to:H!to+D!to1H!to5!sC,I!|FHF!|F;F!|F%F!|F7H!|F9H!|F<I!|F%4!|F&4!|FKNQ2^fL!|F9K!|F$L!|F@K!|FWK!|FAJ!|F:K!|FHP!|FoJ!z=@K!z=:K!z=:K!z=:K!z=+G!z=1K!z=7!s_-L!tO:L!tO:L!tO:L!tO+H!tO1L!tO3!sA,M!{dHJ!{d;J!{d%J!{d7L!{d9L!{d<M!{d%5!{d&5!{dKRQ2^fP!{d9O!{d$P!{d@O!{dWO!{dAN!{d:O!{dHT!{doN!yu:O!yu:O!yu:O!yu+K!yu1O!yu5!s]-P!t5:P!t5:P!t5+L!t51P!t51!s?,Q!{&HN!{&;N!{&%N!{&7P!{&9P!{&<Q!{&%!#il$Q36!{&KVQ2^fT!{&9S!{&$T!{&@S!{&WS!{&AR!{&:S!{&HX!{&oR!y[:S!y[:S!y[+O!y[1S!y[3!s[-T!ss:T!ss+P!ss1T!ss/!s=,U!zNHR!zN;R!zN%R!zN7T!zN9T!zN<U!zN%7!zN&7!zNKZQ2^fX!zN9W!zN$X!zN@W!zNWW!zNAV!zN:W!zNH\!zNoV!yA:W!yA+S!yA1W!yA1!sY-X!sY+T!sY1X!sY,!s;,Y!yrHV!yr;V!yr%V!yr7X!yr9X!yr<Y!yr%8!yr&8!yrK^Q2^f\!yr9[!yr$\!yr@[!yrW[!yrAZ!yr:[!yrH`!yroZ!y#+V!y#1[!y#7\!y#HY!y#;Y!y#%Y!y#7[!y#9[!y#<\!y#%9!y#&9!y#&f[Q!$5sG!$5<%_f^f]O<!#|E$YjS3:Q2YQ1!#~}41!s+11!#|$0u!y<&!s$$S3;!s,%<!s</!s9%=!t&:1Q!sT7>!tX=!s/$3;!sZ3!s^%?g00ZkS3@!us=O6S3A!v@1g00\<S3Bg00\YS3C!sV$!w]&7O1S3DO2S3Ef_f^O;!vP%^8S3F!w4M`f_g00_IS3Gf^O1g00`cS3H!s2&b;S3If^O1Q2!sE$O?!|2'Cg00cSS3J!sD$3J!th&!|S,Cg00dmS3K!sG%K!sG-!y`$3C!s?%!uJ'!#Dk'!#3EBcQ2^fa!#3E8`O1O1!sC&!#3E:`!w[&!#3EO!s[%!#3E;_!#3E9`!t8,!#3E=e!#3EJf0Q!{t%3=Q3>Q3?Q!yG3Q3Efaf`!x{$Q!xvOcfbQ3GfaO1Q3H!s,%I!s,$2!s;$!xg-Q3J!sF%!xb6Q3K!sB%!x]7a!x]8!tvRdfcQ3Gfb!tv%!s,$I!s,$2!s;$!tv2b!tv>b!tv;b!tv5!zSDgQ2^fe!zS9d!zS$e!zS@d!zSWd!zSAc!zS:d!zSHi!zSO!x/NffeQ3!u2$Q3H!s,%I!s,$!uG&!x/1e!x/>e!x/;e!x/6!s{/f!s{>f!s{;f!s{3!y&DkQ2^fi!y&9h!y&$i!y&@h!y&Wh!y&Ag!y&:h!y&Hm!y&N!w4+h!w4>i!w4;i!w44!s]/j!s];j!s]1!wiDoQ2^fm!wi9l!wi$m!wi@l!wiWl!wiAk!wi:l!wiHq!wiUKfl!vn;m!vn1g00fJS3L!#9yCofnf=!#CJ&gOS3M!sY/fo!sR'fnO8!sK%hZS3NQ2Y!sB%fn!w8$g00idS3OfnO1!s5%k;S3P!sM'p!sM,lDS3Q!tY+f!#p0$g00mKS3R!sz%g00nOS3S!va%3Rfog00oWS3!$<r&3EO3Q1=g010dS3U!u|$!sw'0O1g011=S3VQ1@O1S3WO3O1S3XQ!sP'!wA$1Q!s?%!wF%i221x!wK$!wI0!#;<%!v21p!v2+o!v2$Q!v,%!s=$fo!z?%3Ofo!v$$Q!u{%p!sV&!sC%!uv-p!u[+!sf$Q!ul-pQ!ug3Q!u;/r!u;4!u65!|eDtQ2^fr!|e9q!|e$r!|e@q!|eWq!|eAp!|e:q!|eHv!#;TN!xG1r!xG+q!xG/s!xG$r!xG+r!xG/s!sV$r!xG5s!x6+s!xG3s!xGAu!xGG!tl+t!tl$s!tl+s!tl/t!tl$s!tl5t!t[+t!tl3t!tlAv!tlD!z3DxQ2^fv!z39u!z3$v!z3@u!z3Wu!z3At!z3:u!z3Hz!z3O!w}$v!w}$u!w}+v!w}/w!w}$v!w}5w!wl+w!w}3w!w}Ay!w}E!tW%w!tW/x!tW$w!tW5x!tF+x!tW3x!tWAz!tWB!yTD|Q2^fz!yT9y!yT$z!yT@y!yTWy!yTAx!yT:y!yTH~!yTOOfy!wh/{!wh$z!wh5{!wW+{!wh3{!whA}!whC!tK+|!tK${!tK5|!t:+|!tK3|!tKA~!tK@!y3Cp+01AQ2^f~!y69}!y6$~!y6@}!y6W}!y6A|!y6:}!y6Gp+01C!y9O!wb$~!wb$}!wb4p+01@!wT'!s3$!wh2!s:$!wk@p+01B!wnA!tB5A!t-/A!tB6A!tBDC!tB>!y0GEQ2^!sn$!y38!uL$O1O1!sI,!y9:!sP+!y<R!s^,!y?;!vG%!yB8!sc,!yEFG!yEO!wn1C!wZ/D!wn6D!wnDF!wn?!sn+E!t&6E!t&DG!t&<!xpGI!xp&G!xp<F!xp'G!xpCF!xpZF!xpDE!xp=F!xpKK!xpO!wB$G!wV6H!wVDJ!wV=!sl+I!slDK!sl:!xBGM!xB&K!xB<J!xB'K!xBCJ!xBZJ!xBDI!xB=J!xBKO!xBTK!w@DN!w@:fV!#abN!sp$!wS%3!v/$LO1Q3H!s0+I!s0'2!sD'O?Q1Ig011_S3YQ2Y!sh$g012bS3Zp!$k1+3O1g013jS3[g014IS3\!s8$4hS3]Q1C!t>&MO1O2g016:S3^!s=2O7!zI$!t4/7LS3_!t4'bQ3[!s%$!#ul%`Q!t$&H!si+Q!s{&H!s{?8RS3a!s{-!sn+I!sn4I!sn1g019XS3b!ss'!$n+'!w3&1!z^'MO1O6!sW%:cS3c!sW'!sN$!sJ-4!sJ%;lS3d!sG83!sG%=HS3e!xTPO!to%!sp,<g01>]S3f!sT$!w>,!vK,!ue,!s]-5!zv/!~EGR!~E&P!~E<O!~E'P!~ECO!~EZO!~EDN!~E=O!~EKT!~EO!z?'PQ!|E3!{9'Q!|6/O!zD/!s8,!{42QQ!|+0!{w1P!{w4P!si9!{r=P!{r4!si/!{m'Q!{m<P!{m&Q!{h+Q!{G/P!{h&Q!{c%!sB4!#;#$!{^QR!t`%!sk,<Q!{Y1P!{Y+P!{Y+P!{Y+P!{Y4!vK/R!w6?Q!w64Q!w66R!w6?Q!w64Q!w66R!w6<Q!w64R!vr/Q!w61!sB4!w6W!|\$R!sk-!w63Q!w6+Q!w6+Q!w6+Q!w61!#3gFV!#3g%T!#3g;S!#3g&T!#3gBS!#3gYS!#3gCR!#3g<S!#3gJX!#3gVT!zb?S!zb4S!zb6U!zb?T!zb4T!zb6U!zb<T!zb4U!zF/T!zb1!sB4!zbWV!t`%!sk,!zb3T!zb+T!zb+T!zb+T!zb2!vI/V!vI?U!vI4U!vI6V!vI<U!vI4V!v,/U!vI1!sB4!vIWW!t`%!sk,!vI3U!vI+U!vI+U!vI+U!vI/!~'GZ!~'&X!~'<W!~''X!~'CW!~'ZW!~'DV!~'=W!~'K\!~'WX!yu?W!yu4W!yu6Y!yu<X!yu4Y!yY/X!yu1!sB4!yuWZ!t`%!sk,!yu3X!yu+X!yu+X!yu+X!yu0!u\/Z!u\<Y!u\4Z!u@/Y!u\1!sB4!u\W[!t`%!sk,!u\3Y!u\+Y!u\+Y!u\+Y!u\,!|QG^!|Q&\!|Q<[!|Q'\!|QC[!|QZ[!|QDZ!|Q=[!|QK`!|QO!y0'\!y0<[!y04]!xl/\!y01!sB4!y0W!wo$]!sk-!y03\!y0+\!y0+\!y0+\!y0-!u-/^!tj/]!u-1!sB4!u-W_!sp$!sk-!u-3]!u-+]!u-+]!u-+]!u-'!{6Gb!{6&`!{6<_!{6'`!{6C_!{6Z_!{6D^!{6=_!{6Kd!{6O!xZ'`!x>/_!xZ1a!sB/`!xZZb!sp$!sk-!xZ3`!xZ+`!xZ+`!xZ+`!xZ+!te+b!te/a!teZc!sp$!sk-!te3a!te+a!te+a!te+a!te%!z?Gf!z?&d!z?<c!z?'d!z?Cc!z?Zc!z?Db!z?=c!z?Kh!z?O!x9$d!x9/c!x9Zfp+01e!sk&d!x96d!x9+d!x9+d!x9+d!x9&!tGUg!tL$!sm&e!tG6e!tG+e!tG+e!tG+eO1O5!yXGj!yX&h!yX<g!yX'h!yXCg!yXZg!yXDf!yX=g!yXKl!yXO!wsQi!v=&!uD+!$@K$1?oS3!x7$iO1Q1I!sz&!s6+Q3Qg01AFS3h!t1@!t#&hO1O8!wz$!si%!{6%R!s3$Q!%`N'EO2S3iQ1!#kb8k!#|R@!yy1i!yy+i!yy+i!yy+i!yyKn!yy&l!yy<k!yy'l!yyCk!yyZk!yyDj!yy=k!yyJ20!yyK!sH%f0Q!y5%k!y52l!y5'Q!y0Ik!y0'm!sd%!y0-lQ!x{=n!$&OB!t`,m!t`Rl!t`'n!sd%!t`-m!t`>o!#}}>!z[1m!z[+m!z[+m!z[+m!z[J22!z[%20!z[<o!z[&!sI&!z[>o!z[Zo!z[Dn!z[=o!z[K4!z[S!xl,o!xlRo!xl&2!vV%!xl-20!xl=22!$'kB!tNJ20!tN'2!tS$!tN/1!tN>3!$#_<!z:021!z:'!s0%I!s0'2!sD'!z:I6!z:&4!z:;!%rk$!sI,!z:=!%s='!z:R!s^&!z:>22!z:<!sc&!z:F8!#5oT!xZK2!xZ'4!t`%!xZ-4!xZ>6!$,;D25!sf>7!$,5:!y@15!y@+5!y@+5!y@+5!y@K:!y@&8!y@<7!y@'8!y@C7!y@Z7!y@D6!y@=7!y@K<!y@U!wr$7!wr>:!wrI8!wr+8!wr+8!wr+8O1O5g01BX!#DIB!&/z'ra!#DV-,2HHO<!v=$IQ2RQ1E!sD$O2Q2R!sN&!%xB'iO1S3jO2S3kO2S3lO2S3m!sa,2Ip,1SO2S3n!sp$!&#K5!$z{,2!x^%!s$-S3oO2S3pQ!t,%qO2S3r!t,'HQ2I!#~8'!tl$Q1_!#~I+3BQ1b!$ej,2S3sO2!sp$O2S3t!tt/!#r>'!sm,!#rO&!s[0u!s[1a!s[3a!tJ1K!tJ-v!sm-w!sm1T!sm3!$3~,!s[,x!s[0!&3W'2S3y!s^&!%vf4!s%&fO1S3z!vo%{!s,%|O2S3}!vv&~O2S40!t-0!|o+O2S41!t/&!}+,1_!}/3!u`&!sV$2O1S43g01D3S44!sD/S45O2S46O2S47!tL%48O2S49!tI+g01EPS4:!tN+Q2HQ1_Q!s8+!#kw$g01FUS4;!t+1<O2S4=O2S4>!vW'4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4F!#6L%mQ4F!#5=F?!#5=%=!#5=;<O!#5=%=!#5=B!%&]&!#5=R!s^%!#5=>;!#5=<<O!#5=IA!#QCN!v]$1IQ3rQ4E!vfGC!vf&A!vf<@!vf'A!vfC@!vfZ@!vfD?!vf=@!vfKE!vfO!v]$1IQ3tQ4D!vfGG!vf&E!vf<D!vf'E!vfCD!vfZD!vfDC!vf=D!vfKI!vfO!v]$1IQ3uQ4C!vfGK!vf&I!vf<H!vf'I!vfCH!vfZH!vfDG!vf=H!vfKM!vfO!v]$1IQ3wQ4B!vfGO!vf&M!vf<L!vf'M!vfCL!vfZL!vfDK!vf=L!vfKQ!vfO!v]$1IQ3xQ4A!vfGS!vf&Q!vf<P!vf'Q!vfCP!vfZP!vfDO!vf=P!vfKU!vfO!v]$1IQ40Q4@!vfGW!vf&U!vf<T!vf'U!vfCT!vfZT!vfDS!vf=T!vfKY!vfN!v]%1IQ49Q4?!vfG[!vf&Y!vf<X!vf'Y!vfCX!vfZX!vfDW!vf=X!vfK]!vfO9Q4?g01Gn!#N0c!#IS%F!#J&%FQ1EO2O2g01IB!t'i!sN'O2S4GQ2R!s6'Q1M!&V5$4HO2S4I!tC$JZ!tC]A!tC'g01L0Q3i!#PO71!&O~$4JO1S4KO2S4LO2S4M!tM$MC!tMU!&Lo:!%L^$8O1S4NO1S4!$Q~&!s$+S4P!u00g01N_S4Q!#np'4PO2S4R!s-&S!|G$Qp,1Sg01P0S4TO2S4U!s=%!#Q=,sO2S4V!s='!#Pe-S4W!s='!#PG'vO2S4X!s='!#Oo-S4Y!s=&!&Yv+1Q4S4ZO2S4[Q4Q!|E-!#Mx$\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4b!#Lc$4SQ4b!~[Gc!~[&a!~[<`!~['a!~[C`!~[Z`!~[D_!~[=`!~[K!%K1N!v]%1IQ4UQ4a!vfGg!vf&e!vf<d!vf'e!vfCd!vfZd!vfDc!vf=d!vfK!%GDN!v]%1IQ4VQ4`!vfGk!vf&i!vf<h!vf'i!vfCh!vfZh!vfDg!vf=h!vfK!%E$N!v]%1IQ4WQ4_!vfGo!vf&m!vf<l!vf'm!vfCl!vfZl!vfDk!vf=l!vfJ31!vfO!v]$1IQ4XQ4^!vfF33!vf%31!vf;30!vf&!sI&!vf=!sP%!vfU!s^&!vf?o!vf<!sc&!vfF5!vfO!v]$1IQ4YQ4]!vfG7!vf&5!vf<4!vf'5!vfC4!vfZ4!vfC33!vf=4!vfK9!vfO!v]$1IQ4[Q4\!vfG;!vf&9!vf<8!vf'9!vfC8!vfZ8!vfD7!vf=8!vfK=!vfO[Q4\!tG$Q!&y@<!#D9$+03;!%N8%1R<S4cp+03<O!%M{$1SSS4dQ2Y!s;$p,1SQ4T!v`%!s=,!#D5/!sB4_!sB>!#D?,!sB4!#DD,!sB3!#lq'4Z!x<&C!wV$R!wl,f1O2S4e!#lA$!&b/%4fQ47O2S4g!%oX%2O2S4hg01T`S4i!t,&Af4f3O4!w,%S4j!w6+000i234len'!wD$3i242P!s2%4!vL%UlS4k!tu+!$7k'FO2S4lQ29!w9%O2S4mO!sY&W<S4n!w9,!uA,!#lx'!u2%o!s:$fQ4>O2S4pQ!tg1!t_%!tY/XXS4q!we5!y~$!s?+!w&-!s?0!#H1/3!#t3%!#n0$r!sK&=!#ni,4=!zU'!zO1!s$/!~&G@!~&&>!~&<=!~&'>!~&C=!~&Z=!~&D<!~&==!~&KB!~&O!}H$>!y5%!{l+?!}C9?!}C>?!}C>?!}C>?!}C>?!}C;4eQ4gQ4hQ!|g+D!|g1s!z~>Q!|T+?Q4lQ!|<&Q!|7%?!|7/4oQ4pQ!ssBq!v853!s?0!{n9?!{n3!{c+@!{cS!vQ/@!x$9@!x$>@!x$>@!x$>@!x$>@!x$ME!x$1t!x$H@!x$5@!x$6t!x$E@!x$;@!x$;@!x$<A!x$P!#4cFD!#4c%B!#4c;A!#4c&B!#4cBA!#4cYA!#4cC@!#4c<A!#4cJF!#4cN!y}'B!{T9C!{T>C!{T>C!{T>C!{T>C!{TMH!{T1u!{THC!{T5C!{T6u!{TEC!{T;C!{T;C!{T<D!{TQ!vO/D!wg>D!wg>D!wg>D!wg>D!wgMI!wg1v!wgHD!wg5D!wg6v!wgED!wg;D!wg;D!wg<E!wgN!#4;FH!#4;%F!#4;;E!#4;&F!#4;BE!#4;YE!#4;CD!#4;<E!#4;JJ!#4;VF!{;>G!{;>G!{;>G!{;>G!{;ML!{;1w!{;HG!{;5G!{;6w!{;EG!{;;G!{;;G!{;<H!{;O!vM/H!wI>H!wI>H!wI>H!wIMM!wI1x!wIHH!wI5H!wI6x!wIEH!wI;H!wI;H!wI<I!wIL!#3\FL!#3\%J!#3\;I!#3\&J!#3\BI!#3\YI!#3\CH!#3\<I!#3\JN!#3\VJ!zu>K!zu>K!zu>K!zuMP!zu1y!zuHK!zu5K!zu6y!zuEK!zu;K!zu;K!zu<L!zuM!vK/L!w'>L!w'>L!w'MQ!w'1z!w'HL!w'5L!w'6z!w'EL!w';L!w';L!w'<M!w'J!~xGP!~x&N!~x<M!~x'N!~xCM!~xZM!~xDL!~x=M!~xKR!~xWN!zW>O!zW>O!zWMT!zW1{!zWHO!zW5O!zW6{!zWEO!zW;O!zW;O!zW<P!zWK!vI/P!ve>P!veMU!ve1|!veHP!ve5P!ve6|!veEP!ve;P!ve;P!ve<Q!veH!~<GT!~<&R!~<<Q!~<'R!~<CQ!~<ZQ!~<DP!~<=Q!~<KV!~<WR!z9>S!z9MX!z91}!z9HS!z95S!z96}!z9ES!z9;S!z9;S!z9<T!z9I!vG/T!vGMY!vG1~!vGHT!vG5T!vG6~!vGET!vG;T!vG;T!vG<U!vGF!}XGX!}X&V!}X<U!}X'V!}XCU!}XZU!}XDT!}X=U!}XKZ!}XWV!ysM\!ys050!ysHW!ys5W!ys5!ssB!y#$W!ys;W!ys;W!ys<X!ysFg01Yl!#4/&g01[Fg01[a!s8'!}[$g01]3!s83^A!s\-_FQ2zg01`\S51g01a`g01bdQ1<g01cJO2O1Q2{Q5!xR$!vD$g01dW!sw%1g01f0!s2&!td%fIO!$xA$g01gHS52!t:-hJS53!%vG&!s%/`O1S54O1S55O1S56O1S57O1S58O1S59g01iZS5:O5Q!sv,Q5:Q!sA$jjS5;!%='&!sF+YQ53Q59Q!s\1Y!s\%Q5;O!$x5F3]!}S&[!}S<Z!}S'[!}SCZ!}SZZ!}SDY!}S=Z!}SK_!}SN!vm+[!w'8\!w'-!wq%!+$0:!w%$O5!x#0^!v-$?Q1MQ2;O1S5<O2S5=Q59!$vU,2<O1S5>O2S5?!sf>mO1S5@O2S5A!sf%Q1`Q5?!'i}$5B!'i}$5C!sh=19O1S5DO2S5E!sh,!tV&2kO2S5F!st&G!st&H!st:!sT%I!v7$F!t@>:O1S5JO2S5K!{F%l6Q5Jg01m>Q!$t,05L!sm>2Q12Q2!|X$MO1S5N!sY%O!vf-!uN%P!t~;UO2S5Q!sV/!wP$R!tCC1~O1S5SO1S5TO1S5!sn$VQ59Q2x!$t~$nZQ29g01o7!uE&Q4HO2S5W!$zd-Q!s5/n010!s#$20000S5X!upD!%\<%S5YO2S5Z!yU1!$S1+!'u`+2S5[!uQD2Q!%}9$S5\!s[']!v@/!t;$^!vp;nO2S5_!sV$!sx%j!sr%`!{%>=!t4%a!z~-[!z0&b!z0&c!t>;AO2S5d!t>'fO1S5e!uY@22!uL'f!t>-^!t>&g!t>&h!vEGg!uQ%i!sw'j!wH;!%%H$!+%[25k!t3:3|O2S5l!tm-k!tm&m!tm&n!v,;IO2S5o!}7$!u}A5!$cI%S5p!t6$m!sT:!#4/$q!{A$4!x2>J!ss%r!uy-!xz%s!tUA!'?K%S5tQ59!$]f'!sY<!zR$2S5u!t6$|!wlF4NO1S5v!w<,w!yC'kO1S5x!#7|-!sf-3{O1S5yO2S5z!th$1S!&$G0!s$C!#<iF!%_q%3!%_q;3!%_q&3!%_qB3!%_qY3!%_qC3!%_q<3!%_qJ3d!#<iV`Q!#;Z$!#;F3aQ!#;3$!#:u3aQ!#:b$!#:@3aQ!#:59aQ5K!s?$L!s?5O!s?$P!s?5Q!s?$R!s?5V!s?$X!s?5Z!s?$[!s?5]!s?$^!s?5_!s?$`!s?5a!s?$c!s?5dQ!~U7aQ!#5?$!#5%3aQ!#4_$!#453aQ!#4&$!#3l3aQ!#3a9aQ!#3L9aQ!#3A9aQ!#31$!~}4aQ!~h?aQ!~X:aQ!~6%!~-1aQ!}s[!t&/b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+;b!z+@b!z+;b!z+8b!z+Y!#8wF!%jQ%3!%jQ;3!%jQ&3!%jQB3!%jQY3!%jQC3!%jQ<3!%jQJ3h!#8wVd!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X;e!}X@e!}X;e!}X8e!}XZ!t$/f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi;f!yi@f!yi;f!yi8f!yiW!#8AF!%u:%3!%u:;3!%u:&3!%u:B3!%u:Y3!%u:C3!%u:<3!%u:J3l!#8AVh!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=;i!}=@i!}=;i!}=8i!}=X!s~/j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN;j!yN@j!yN;j!yN8j!yNU!#7cF!%~|%3!%~|;3!%~|&3!%~|B3!%~|Y3!%~|C3!%~|<3!%~|J40!#7cVl!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z;m!|z@m!|z;m!|z8m!|zV!s|/n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3;n!y3@n!y3;n!y38n!y3S!#7,E4!&/N%4!&/N;3!&/N&4!&/NB3!&/NY3!&/NC3!&/N<3!&/NJ44!#7,U40!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_:41!|_?41!|_:41!|_741!|_T!sz/2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp;2!xp@2!xp;2!xp82!xpQ!#6OF!&7c%4!&7c;4!&7c&4!&7cB4!&7cY4!&7cC42!#6O;4!&7cJ48!#6OV4!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D;5!|D@5!|D;5!|D85!|DR!sx/6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU;6!xU@6!xU;6!xU86!xUO!#5qF!&@<%4!&@<;4!&@<&4!&@<B4!&@<Y4!&@<C4!&@<<4!&@<J4<!#5qV8!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%;9!|%@9!|%;9!|%89!|%P!sv/:!x:;:!x:;:!x:;:!x:;:!x:;:!x:;:!x:;:!x:;:!x:;:!x:;:!x:;:!x:;:!x:;:!x:@:!x:;:!x:8:!x:M!#5;F>!#5;%<!#5;;;!#5;&<!#5;B;!#5;Y;!#5;C:!#5;<;!#5;J@!#5;V<!{f;=!{f;=!{f;=!{f;=!{f;=!{f;=!{f;=!{f;=!{f;=!{f;=!{f;=!{f;=!{f;=!{f@=!{f;=!{f8=!{fN!st/>!ww;>!ww;>!ww;>!ww;>!ww;>!ww;>!ww;>!ww;>!ww;>!ww;>!ww;>!ww;>!ww@>!ww;>!ww8>!wwK!#4]FB!#4]%@!#4];?!#4]&@!#4]B?!#4]Y?!#4]C>!#4]<?!#4]JD!#4]V@!{K;A!{K;A!{K;A!{K;A!{K;A!{K;A!{K;A!{K;A!{K;A!{K;A!{K;A!{K;A!{K@A!{K;A!{K8A!{KL!sr/B!w\;B!w\;B!w\;B!w\;B!w\;B!w\;B!w\;B!w\;B!w\;B!w\;B!w\;B!w\@B!w\;B!w\8B!w\I!#4#FF!#4#%D!#4#;C!#4#&D!#4#BC!#4#YC!#4#CB!#4#<C!#4#JH!#4#VD!{0;E!{0;E!{0;E!{0;E!{0;E!{0;E!{0;E!{0;E!{0;E!{0;E!{0;E!{0@E!{0;E!{08E!{0J!sp/F!wA;F!wA;F!wA;F!wA;F!wA;F!wA;F!wA;F!wA;F!wA;F!wA;F!wA@F!wA;F!wA8F!wAG!#3IFJ!#3I%H!#3I;G!#3I&H!#3IBG!#3IYG!#3ICF!#3I<G!#3IJL!#3IVH!zm;I!zm;I!zm;I!zm;I!zm;I!zm;I!zm;I!zm;I!zm;I!zm;I!zm@I!zm;I!zm8I!zmH!sn/J!v~;J!v~;J!v~;J!v~;J!v~;J!v~;J!v~;J!v~;J!v~;J!v~@J!v~;J!v~8J!v~E!~kGN!~k&L!~k<K!~k'L!~kCK!~kZK!~kDJ!~k=K!~kKP!~kWL!zR;M!zR;M!zR;M!zR;M!zR;M!zR;M!zR;M!zR;M!zR;M!zR@M!zR;M!zR8M!zRF!sl/N!vc;N!vc;N!vc;N!vc;N!vc;N!vc;N!vc;N!vc;N!vc@N!vc;N!vc8N!vcC!~5G!+/r%4!+/r;4!+/r&4!+/rB4!+/rY4!+/rC4!+/r<4!+/rJ4T!~5WP!z7;Q!z7;Q!z7;Q!z7;Q!z7;Q!z7;Q!z7;Q!z7;Q!z7@Q!z7;Q!z78Q!z7D!sj/R!vH;R!vH;R!vH;R!vH;R!vH;R!vH;R!vH;R!vH@R!vH;R!vH8R!vHA!}WG!+,b%4!+,b;4!+,b&4!+,bB4!+,bY4!+,bC4!+,b<4!+,bJ4X!}WWT!yt;U!yt;U!yt;U!yt;U!yt;U!yt;U!yt;U!yt@U!yt;U!yt8U!ytB!sh/V!v,;V!v,;V!v,;V!v,;V!v,;V!v,;V!v,@V!v,;V!v,8V!v,?!|yG!++X%4!++X;4!++X&4!++XB4!++XY4!++XC4!++X<4!++XJ4\!|yWX!yY;Y!yY;Y!yY;Y!yY;Y!yY;Y!yY;Y!yY@Y!yY;Y!yY8Y!yY@!sf/Z!uj;Z!uj;Z!uj;Z!uj;Z!uj;Z!uj@Z!uj;Z!uj8Z!uj=!|CG!++J%4!++J;4!++J&4!++JB4!++JY4!++JC4!++J<4!++JJ4`!|CW\!y>;]!y>;]!y>;]!y>;]!y>;]!y>@]!y>;]!y>8]!y>>!sd/^!uO;^!uO;^!uO;^!uO;^!uO@^!uO;^!uO8^!uO;!{eG!%L-%4!%L-;4!%L-&4!%L-B4!%L-Y4!%L-C4!%L-<4!%L-J4!%L-V4`!x{;!%GV:4!%GV:4!%GV:4!%GV?4!%GV:4!%GV74!%GV;!sb0!%B^:4!%B^:4!%B^:4!%B^?4!%B^:4!%B^74!%B^9!{/G!%B>%4!%B>;4!%B>&4!%B>B4!%B>Y4!%B>C4!%B><4!%B>J4!%B>V4d!x`;!%=f:4!%=f:4!%=f?4!%=f:4!%=f74!%=f9!s`0!%8n:4!%8n:4!%8n?4!%8n:4!%8n74!%8n7!zQG!%8N%4!%8N;4!%8N&4!%8NB4!%8NY4!%8NC4!%8N<4!%8NJ4!%8NV4h!xE;!%3v:4!%3v?4!%3v:4!%3v74!%3v7!s^0!%-~:4!%-~?4!%-~:4!%-~74!%-~5!ysG!%-^%4!%-^;4!%-^&4!%-^B4!%-^Y4!%-^C4!%-^<4!%-^J5!%-^V4l!x&;!%&-?4!%&-:4!%&-74!%&-5!s\0!$}6?4!$}6:4!$}674!$}63!y=F5!$|n%5!$|n;4!$|n&5!$|nB4!$|nY4!$|nC4!$|n<4!$|nJ5!$|nV50!wg?5!$x>:5!$x>75!$x>3!sZ0!$sA:5!$sA75!$sA1!xZG!$ry%5!$ry;5!$ry&5!$ryB5!$ryY5!$ryC52!xZ<5!$ryJ5!$ryV54!wG;!$nD75!$nD1!sX0!$iG75!$iG/!wwG!$i#%5!$i#;5!$i#&5!$i#B5!$i#Y5!$i#C5!$i#<5!$i#J5!$i#V58!w+8!$dJ/g020[p!'8E%g021!'ZRT!'U~'HO<O!,a=%g023BS5!,Ie$!&$/$|Q2IO3g023b!sp&3HW!'y_%2RQ1MQ2KO!,fs-2Q2R!s5,!sG$!,-e$2g0251!sk:!,$=$C!sk-H!s5,!'Y_%!&/8$}!sq&6@!ui^Q57Q1Qg027WS5~g0283S60g028^S61Q57Q5!-$h%1M!/-?$62!v/%63g0296S64g029[S65Q1CQ6!yy%Hg02::S66Q57Q62g02:\S67!sH$2O2S68Q59Q2AQ!s:%2AO2O<Q2{g02;6S69O1g02;bS6:Q!s3&<BS6;Q1C!s3%`S6<!s3'=>S6=g02=bS6>!s;'>MS6?g02>lS6@Q6@g02?LS6Ag02?lS6B!xR%@WS6C!tc,Dg02A:S6EQ!s<%!u^%FO4g02AaS6GO7g02BAQ!t6&Q6!sG$Hg02Bcf0f2Q67Q2xg02CUS6IO2S6JQ1J!s9%D5f0f2O2Q6IO3dg02Da!t2$If1O3O4S6Ki254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q63f0i287__arith!s<$8O4i297liafas!sO%9O>Q3R!y4%g02E@S6LQ1C!ux%E]S6Mg02F9S6N!s<%O2S6OQ57g02FYQ4P!yh%2sp!ym1O6g02GeS6P!s]%Q2IQ2IO4S6QO4S6R!|:$HES6S!sF&6R!&Ai$=!{S'!&D\%g02HbS6TQ1<f0O2S6U!z/%6UQ3!{J$S6Vp+038f1f2f1f0O2O2i2:2HxpB012:!s+$2Q1=Q6V!+6>-5@!+6>0!sQ$1122g02ILS6W!|F_3\!,2s'1QQ5~Q60Q61!s=-!u;%2I!~3'O2S6XQ64Q!|71Q66Q3\Q2I!{q'!yM$Y!t',!~q&!sD%!sr-Z!|?$!|,$Q!|5&Q!|0&Q!|'&Q6=!zi,?Q!{o$Q6AQ!{e$!{J'!t>$[Q!{[+!t1-\O4Q6GO7Q6HQ6K!zU%!zI%!z@'Xf0!z5'!z&%!v'1!,64&[Q59O1S6]!#3Q+3O1Q1]O2S6^!v3:!uw3ZQ6]Q1]!v$'!sb$_!u{d\!up-!sy$`!ukD^!uk3O@g02JcS6aQ6MQ6OQ3\g02Kj!|K?S6bQ!|8%c!s['!ug&!s?+dO2Q!zcd57!z^357!zY+!#5M$e!zT@Y!#7i$Q68!w2d!y|%D!w#De!yl@57Q!y_'62!w{&f!u99!u0'!yP'!yEeD!u9$!y:Ef!u93S6gO@Q6aQ!x^+57!xY,h!xYe!yT&!x^3!s=+!}11!xh%i!}1L!xrl\!xrJi!xr4!v_+dQ6hO2p+05?!-AZI!'UV&5Cp+05Bp+05!'t}%!-8h2!-?P;4PO6S6j!t61Q3E!s|,!-95N!t_+D!sf$!+I?$5BO!+I?%!s0%I!s0'2!sD'!-2F0!sO+!-,>8!sE+!-$r5!sB+!#E?'!-?/Ip+05!+9T%5!+9T;5!+9T&5!+9TB5!+9TY5!+9TC5!+9T<5!+9TJ5!+9TO!y`1!yA:!s'$D!yAX!un$F!yA&E!yA+E!yA+E!yA+E!yA7E!yAAE!yA>EO!-?k_!u9+!u#$G!u9&F!u9+F!u9+F!u9+F!u97F!u9AF!u9>FO!-@-Sp+05!+>@%5!+>@;5!+>@&5!+>@B5!+>@Y5!+>@C5!+>@<5!+>@J5!+>@O!xeQ!x&$I!xe&H!xe+H!xe+H!xe+H!xe7I!xeAI!xe>I!xe6!-711!}`:!t%$Jf5!#8v%!--]/!sF%!um'+05J!--c,!sC,!s?$!x~$3O!s3%1!s3$P!sL-p!sL/Q!t[,+05K!ua%3R!sx+!,gy05!,bqC!xC$!+p8<!s$'!uW9L!uW/K!uW2L!uW'K!uW/K!uW2L!se,!uW7L!uC/L!uW6L!uWDN!uWF!~FG!'2=%5!'2=;5!'2=&5!'2=B5!'2=Y5!'2=C5!'2=<5!'2=J5!'2=N!y'5N!y'/M!y'2O!y''N!y'/N!y'2O!se'N!y'8O!xo/O!y'6O!y'DQ!y'Ff6!#4tR!w,$P!#4t%O!#4t'O!#4t'O!#4t'O!#4t&!,JD&5!+8P,1!,b2<5!,`\/!s8,!,US05!,b2>5!,b23!si;!,K|;5!,b235!,b255!,b2;5!,b235!,an-5!,b20!sB5!xZ%e!wcP!y0$Q!sk-!,3=15!,b2'5!,b2'5!,b2'5!,b24!#3:EU!#3:%S!#3:;R!#3:&S!#3:BR!#3:YR!#3:CQ!#3:<R!#3:JW!#3:N!yy'S!{YIR!{Y4R!zn6!,^q>5!,^q35S!si9!{Y=S!{Y4S!{Y6T!{Y<S!{Y4T!{=/S!{Y1!sB4!{YWU!t`%!sk,!{Y3S!{Y+S!{Y+S!{Y+SO!,je=5U!w6?T!w64T!w66!,c%>5!,c%35!,c%55!,c%;5!,c%35!,be-5!,c%0!sB5!w6WV!t`%!sk,!w63!,c%'5!,c%'5!,c%'5!,c%2!#3gEY!#3g%W!#3g;V!#3g&W!#3gBV!#3gYV!#3gCU!#3g<V!#3gJ[!#3gVW!zb?V!zb4V!zb6!,`K>5!,`K35!,`K55X!zb<W!zb4X!zF/W!zb1!sB4!zbW!t`&!sk,!zb3W!zb+W!zb+W!zb+WO!,je;5Y!vI?X!vI4X!vI6!,cn;5!,cn35!,cR-5!,cn0!sB5!vIWZ!t`%!sk,!vI3!,cn'5!,cn'5!,cn'5!,cn0!~'F!'5z%5!'5z;5!'5z&5!'5zB5!'5zY5!'5zC5!'5z<5!'5zJ5_!~'W[!yu?Z!yu4Z!yu6!,a};5!,a}35\!yY/[!yu1!sB4!yuW]!t`%!sk,!yu3[!yu+[!yu+[!yu+[O!,je95]!u\<\!u\4!,d?-5!,d[0!sB5!u\W!{8$]!sk-!u\3!,d['5!,d['5!,d['5!,d[-!|QFa!|Q&_!|Q<^!|Q'_!|QC^!|QZ^!|QD]!|Q=^!|QKc!|QO!y0'_!y0<^!y04!,c%-5!,c%0!sB5!y0Wa!sp$!sk-!y03_!y0+_!y0+_!y0+_O!,je75!,dm-5`!u-1!sB4!u-Wb!sp$!sk-!u-3!,e1'5!,e1'5!,e1'5!,e1+!{6Fe!{6&c!{6<b!{6'c!{6Cb!{6Zb!{6Da!{6=b!{6Kg!{6O!xZ'c!x>/b!xZ1!,ck-5c!xZZe!sp$!sk-!xZ3c!xZ+c!xZ+c!xZ+cO!,je25e!te/d!teZf!sp$!sk-!te3!,eR'5!,eR'5!,eR'5!,eR&!z?Fi!z?&g!z?<f!z?'g!z?Cf!z?Zf!z?De!z?=f!z?Kk!z?O!x9$g!x9/f!x9Zip+05!,dO%5g!x96g!x9+g!x9+g!x9+gO!,jeQ!tG+j!tL$!sm&h!tG6h!tG+h!tG+h!tG+h!,N_I5m!yX&k!yX<j!yX'k!yXCj!yXZj!yXDi!yX=j!yXKo!yXO!wsQl!v=&!uD+!ws3k!ws+k!ws+k!ws+kO1O5f0!sZ2l!sZ+l!sZ+l!sZ+l!xO$!v0&C!#_w/m!#H;$s!vP,C!#S`/!sF&!#w67!#I&,!sM&K!sM2g02M=S6kQ!,H9$!sO&1Q4<!so/1_!xV6m!xV'S6lQ!,I~$!s<'S6mO2!'aS$1!,%l&!s9$2RQ43Q6l!wo/!{>F6!$^5%6!$^5;5!$^5&6!$^5B5!$^5Y5!$^5C5!$^5<5!$^5J6!$^5N!yC5o!yCA60!yCH!sM'!yC3Q!y>-!sJ$!y>G6!+o['S6n!y>+!s<%S6o!y>5o!y>,n!y>0!uH81!uHI1!uHF1!uHK1!uH,p!uH,!s<$S6q!uH5q!uH,p!{^Q!$a9%6!$a9;6!$a9&6!$a9B6!$a9Y6!$a9C62!{^<6!$a9J68!{^[H!t5'!xtF4!xtF4!xtK!+t3'S6r!xt,!s<$S6s!xt5s!xt,r!{<>!tw$5!twF5!twK5!tw,t!tw,!s<$S6u!tw5u!tw,t!zkO!$d,%6!$d,;6!$d,&6!$d,B6!$d,Y6!$d,C6!$d,<6!$d,J6<!zk[I!t5'!xKC8!xKK!+wi'S6v!xK,!0qk$6w!xK5w!xK,v!zB2!tN/9!tNK9!tN,x!tN,!0a>$6y!tN5y!tN,x!yqM!&Fd%6!&Fd;6!&Fd&6!&FdB6!&FdY6!&FdC6!&Fd<6!&FdJ6@!yqQ!wz/;!wzK!,b:'S6z!wz,!s<$S6{!wz5{!wz,zO!#4d1!t/8!+t:'S6|!t/,!0UD$6}!t/5}!t/,|!y%K!&?0%6!&?0;6!&?0&6!&?0B6!&?0Y6!&?0'S6~!y+<!&?3<6!&?3J6D!#3wS1_Q6~!wB,!tx&!w?2!sE+!,dT%!wK&!u_5!,dt-2!sf6A!sfB!+lV,!xJG!&7S%6!&7S;6!&7S&6!&7SB6!&7SY6!&7SC6!&7S<6!&7SJ6!&7SN!w:2C!w:B!$SZ,g02N!t=$F!#R['+06Efg!$w/,6F!'rD'IO2S70Q59!#i8'O5g02O!wZ$G!si/Ffh!si/G!'yI'@O2S71Q55!v/&F!sj&Q1!sQ&H!#j<:6GO1fXO7!s|,HQ!,uT-!tl%2!tl$!,s=,g02R<S73!sk,!us$5g02SW!so&I!tB<HO1fY!tB/I!tB05DO2Q59g02Tc!sX,!uI&V?!sZ&J!t,<IO1fZ!t,/J!uI1kO!uF'!zP?!+\8-5g02WK!st&K!tG<JO1f[!tG/K!uN1JO2Q55!yj,J!uL+XX!sX&L!t'<KO1f\!t'/L!t'1<!vS'Ye!sX,!t,&[B!sZ&M!t,<LO1f]!t,/M!t,1yO2S74!$~y-\!v/'!/+U;6MO1f^!s{/NQ2oQ59!#36+M!tr+]TS75Q1CQ70Q1C!}p$?Q6:!/^:$76O1S77g02^0S78!st&PQ1Sf0O1Q59O4g02_0S79Q76g02_RS7:!|b02O2S7;O3i2;1z!~F$;f8p,1Sg02`OS7<!uO$1O6Q1JQ77Q!t4+OQ!}8$S!t6&Q7;O3Q!ty&2!ty&!sV/Q!td/Q!t_$Q!tZ&!,|g-!|K+!,g:&2!#4I$!tg$7!w@,7!,:#+!tl7PQ1U!t8KO!t8/!0&W-!tU&!$tm'3!s@5b!/iRDp+06!$C]%6!$C]4xQ1=g02a0S7=!t#&R!t#%2S7!1#Q4!13Q-2!s;4!s2$!$P:'!s$:S7?!0zA$7@!t,7!0'P1!s81!+&6%!t$<!1,b%7B!+3<0!uq,!#;j=!$F,Y6!$F,C6!$F,5xQ1=Q7!1'Q:!ut-2\O1S7C!ua5D!ua&E!wj=!s5$!sb7F!sb&G!vE1!#=BF!$G]Kp+05d!zo0Q!{1/g02aM!z/4Hg02aoS7I!s_0!sF&3Q7>O2S7JQ!zi+S!s`+KQ2xQ!s^2!0@\&S7L!|3G!%s1%6!%rf$S7M!|63f2Q7@Q!ys7!%sAB6W!w?%NO1O3S7O!yyR!%sG,S7P!sj%Q!z#6V!sA%R!z&5f2Q7EQ!x_W!%s]9S7S!xb5S7Tf1!wI0U!wI+U!$wj$p-0!s%8Q1C!s%,2zQ69g02bRS7Vg02c>S7W!%1S$cgS7X!s1%dP!s-%e!1?5%2S7Yg02eOS7ZQ1CQ59O2S7[O3Q!s6%3\O2S7\!z:$f8S7]O2S7^!t;%Q!s/6VQ!tC$!sd&58O2S7_!s:15O2S7`!s4'4O2S7aO3O3Q!t'%b!sq'b!t4=!s/G!snk!s/~!s/7!$|C$!11n-!s$WS7cQ!%;:+fdS7d!wH$!s+3g02gBS7eQ1Cf!wP$ff4!$}_&O4!s2/S7gf1!sa'!sV$!{7$h!sJ1i!s[$!sL%!s=&!s6+!s\%3O2S7j!s\1kO4S7lO4S7mQ!%<~+g`S7n!%#%8!%#@=g02hDS7o!{|$2!{K+pg02hgS7q!%1Z&bO2S7r!%#e%S7sQ3VQ6@O1Q!tB9g02iNS7t!t^Wj2S7u!ux$!td%NO2S7v!tW&3oO2S7wO3S7xg02jUS7y!sO'!}B$z!%%Y'!%&->!t/&z!s|'|O2S7{O3S7|Q7yQ7v!sl&O7S7}!ubBQ!u]V!tO%g02k<S7~!uc-ZO2!tb&4PO2S80O3S81Q!s-%2!tj$!uXJ!u?$81!u?,83!u?w!tc&v!tcIx!tc44!tcYg02k_S85!sB:lCS86!sB7f6O6S8!vZH!{`&mO2S88!u$+Q!tB9!%>2F!#Ba5!s%A1!s%Q!-7J'!s$\S89O2S8:!y~1!vh:7O6S8;!x4%<!yqZ!vk:!t@:8O6S8=!yyH!wwb!uy&v!uyB9O6S8>!uy%?!uy~!uy,:O6S8@!}IG!uyi!}b+S8!tb<;O6S8B!u|%C!u|C!ue;!t+<<O6S8DO7S8E!t&C!y/ApQ7qQ!%H'+!sr'!tE:=O6S8FO8!s$3!%<%:i2<4__x1pB012<i2=4__x!#F4$=i2>4__x!#U9$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%Ai2B4__p!s^%Bi2C4__p!s^%Ci2D4__p5!s4$Di2E4__p6!s4$Ei2F4__p7!s4$Fi2G4__p8!s4$G!#GCG1JQ1Cf0!#G}$8GQ2PQ!,i^$3!#<o$8Hf4!#d@$1_f4Q3|O2f3O2O2S8I!sS+Q29f3!#:e%J!s-$f5!s[+5!#<b$8KQ8J!s_%L!s_04!s_&M!s-&N!sb1!tS$OQ8M!sb%PQ2PQ1If8!sH&7!t+&QQ1mO!#jh+89f7O2S8Rf9!s^%S!s^&;!s^,!t$$T!s^-8Rf<!sT%U!sT&>!tu,7!tm&V!s-&W!t?3Q8VO2f?!sg%X!s=,29f8!sZ&YO2S8ZfAO2S8[!wA&8!#Q|+S8\fD!#M1'!s+S12<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0!#R:F\!#R:%Z!#R:$8]!#R:,7@!s@,!#Qy=!0e|$8^!un%_!#QyQ!0ao%S8`O1S8aO2S8b!sp%c!#R#5X!sA%d!#R#/7EO3S8e!#QiD^!#Qi98f!#Qi4Q4M!yH&!-:U%Q4LO2S8g!#n$&RO2S8hQ2RQ3p!sB&iQ!-f&$3}!s7&jQ3y!#eD,1!%R=$!#Ra%XO1f2p+01Hp+01Ip+01Jp+03Pp+03dp+03hp+03lf6OE!%IU$i2H;!%]D%_de!%^$$Hi2I1E!u+$If0O1Q3UQ7UO1S8kg02lgS8lg02mHS8mg02nPS8n!#bi%Wg02oVS8o!wM$g030ZS8p!wc$zQ1C!#g>$z!s6$?!s9'!%Ml$!s=&!#ki+!sC$!#b,$!s@%!xbA!$pv,!t0'Q!s>&!s6'S!sQ/S8qQ2{Q1C!#PC4g0317S8r!s0$2>S8sg033AS8tO4S8uO3S8vg034ES8wg035MS8xg036US8yg037]S8zQ3[!s%o6]O1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9Fg038eS9GQ5y!w1$1cO2S9HQ1m!tx$\O1Q9GQ2IO1O4S9IQ2zQ8mg039mS9JQ6Ig03;5S9K!sL'!sT/L!sT%Q8wQ9FQ5yQ59Q8zQ!tW%MO4S9N!sH,8xQ8yQ9MQ9GQ5@!tZ-O!tZ:P!sb&9JQ2}g03;gS9Q!tU7R!tU-MQ5@Q55Q!x?/!v$%SO1S9TO1S9UO1S9VO4S9W!t1/Q9KQ9VQ9GQ1bO1S9XO4S9Y!sH1Q!sH'!#82%1S9ZO4S9[!u^4F!tp$nO1O2S9\!ua&]!ua:^!t4'!vp12n!vp&3[Q!u+%_O1S9`O4S9aQ2{Q8mO1O3S9bO3S9cO3S9dO3S9eO3S9fO3S9gO3S9hO3S9iO3S9jO3S9kg03<YS9!,+R%6W!}z,3|Q74p+031!#_v'!}?$!%Wg1!#X/$!uP$!#Wn'!#DdQ!#N3@[Q!#Ur+3O2S9n!#FJ&9o!#C}:3O6S9pO7S9q!#DP'9o!#C}<!#Cu$!#CC$S9r!#B#&!$'?%f0O2S9s!u[%t!s:&!s3$u!#=83@S9vf0Q3~!#84++044O3!#7W$!#7H$S9w!%\V%!%aIe7{!%[UB!-x'%|O2!%[]&!%[[$S9x!#eA1!#Dg%!xR4!#]q/!s632!#^%&hf2!#]w+O4O4S9y!y%C!#Meg4O6S9z!#[rF9nQ7{O3S9{!#MsI!t@:5O6S9|!t@A!t2$g03=nS9}!tQ$rQ10Q!'#L$S9~!tJ+!#L5,!|Gn!#R[%!#],$vQ80O3!|G':0Q87O7S:1!tG+!u@EQ!u;/!$\C$S:2!u;'8!|kH=!|q%!#M-$!#L~$!z:4PQ1If!#JC&0!#Iy$:3!#H`+f3Q2RQ:3Q4L!#C#$!#H]/2Q4PO2!#Kk$S:4!sm&2!sm$!-Xx+!u5$2S:5O2!#H8?!#H+/f0!#D1%8!$#|-Q3y!#CJ$!~N-!#C8$lO7!~S0:6!~S&!|p6!#6:,!xZW9n!xZ$!{I'!#]?$5yO2S:7O3S:!{N'S:9!soA:8Q6EQ9{!{~,!xC@Q!#5|&f0!wt%!tB%:O2S:;Q2HQ::Q:3!#Gl$112<f0!$%B,S:<!v>/O:Q2WQ76Q76!#IC%!$%]-X!#JX$g03>QS:=Q!#E{$ZQ!#EvaV!s@&7PQ!#EN-W!#EN'7N!#E?:Q8rO3Q8sQ8tO4S:>Q9HO2!ze%!%C2'!$'\&f0O2S:?!$&v&g03?US:@f0O1Q:=Q:>!#>?'2O3S:AO2i2J2bs!w+$JO2eQ!#Hs+Q8uQ9IO4eS:BQ8lQ8mQ8vQ9LQ9jQ6Y!#vR%:=!sM$!s{'S:CQ:CO3eS:D!sq3L!sq$E!sq-NQ9ig03@RS:F!sQ+!$2Z'p,1Sf9g03A`S:G!w>'!#Vm&!sD$0!$/-&!{WH!{@DqQ!#>2'!zMAS:H!tW+f0!tU%1!s>$If0!$1y$!z0/Q!&3i%!~u%3BQ2AQ2D!%|\$:!#Wv$:KO2g03B>S:!%YY$:K!uJH!#7nP9o!#:ZJwO3S:M!#7421!#74%N!~E+O!#^Y-!tCY9n!~i$!t5+<O3S:P!t0+QO7S:R!#8DB!wU$IQ9s!#7v+oO2S:S!/3u$:T!#7e$9uQ2Hf!1z/&S:U!#76-!x%%p+04HO2!#38/3O6O8!#3<E!|r'FO2S:VQ5y!}Z$59O4Q!}K,Q!}F1MO2S:WO3!#UW%!};7N!|H$X!|H-PQ9hQ!#Gs+!yH$3oQ71p+03E!yP&9rQ!#DR$q!uN,!#DM/!#DJmw!#DJIo!#DJ2!#DGH!#Cfr!#CKB!{a%!#C=E!#BzB!|R&!#BbN!#AcJ!t%%!#AP~RQ:S!#AF3S!#AF+!#A,-oO2Q!#@u[p,1SO2Q3np,!&0S$S!#\x'!#@k1!#@h~!#@h5@O2S:YO3S:Z!#4?'[!w]BZQ6EQ:M!#@h[!tB$\O2S:]Q2HQ:\Q:S!#@h-!#9V4!#@`G!#3v&O!#>{6:?O3Q:A!#42=PO4eS:^!#42,RQ9gQ!#=}4R!sO$_!sO-WQ9fQ!#=x-!$PO,VO1!s0,f?Q:GQ!#_{/!#<T&!#Af+!#>3+S:`!x}&:HQ:If0!#ce+!v>1S:aQ5{!s|/!#<w15O1S:b!#8a$cO2S:dQ:L!sV-:c!$89=!|D&!|J&!$31$!$6g'X!s+$Y!$7V&!&>s&S:eO3S:fQ7\!$6Y&:g!sc&!s/5!su,[!$7S06O2S:hQ7`O!$7H':i!sd'i!sv<!s/H!snk!s/~!s/7!$7Hi:j!#W;1!s+&gf4Q7iO4S:kf1Q7lO4S:l!#::Ag03BaS:m!#4CXqQ!$5_+:nO6S:o!#~yC!$3JC!$1SD!$08D!$'LD!$$sD!#~?E!#}]`!v`%!#}]'S:p!#F,r0Q1:!z/$!#8>&S:q!#~FL!#=03>!s+$?!#=<5B012C!s+$D!s+$!#q1$F!#4BD8Gg03CES:r!#=,$S:sQ8IQ8LQ8PQ8SQ8UQ8XQ8[Q8\!#bi+9O2S:tQ2Hf9!&W6&J!#>5$S:u!#yPU!#yVg!#>q$8gQ8hQ!#uJ$!#u?kDS:v!#<B/!#IjLWQ5@!#I_$5!#I_>VO2!#I\-S:w!#<S3WO4S:xe!#<&,YQ9ef0!%{~&!#Sv'VO2S:y!s4'X!#T|$zO1!sx4YO4!su/[Q9df4!sr'!sg+ZO2O3!sb4[!sb1^Q9cQ!#l/92o!#l/$9wQ9xQ!#\o~!#\o62nO2S:{O3S:|!~G+}!#C,A|!#\o`!tB%~O2S;0Q2HQ:~!#\o/Q!#\bU!y?']!#C$X^!wu1LQ9bQ!#Ye/!#qt'!#Bk-!$dU$8qQ8qf8!#B]%8qQ!#BV'7N!#Y\3!#BL'!#{q&XO1O1S;1!#XD3Q8qQ:KO2Q:L!s1%!#Wz^:R!#7a'!#UfOHf0Q2VO2S;2O2Q!#UI2Q;!%Fu$!#UH[V!xy$!#U=C`!~\1!x+4aO4eg03CbS;3!ww%O2O6O6O6S;4!s/%!s$,g03DCS;5!sh/!#ws%IQ9kO3O4S;6eQ;6g03EJS;7!sy$!t@'XQ:>O3S;8!s['aQ!#xY1!#xk+!#y[&!#z3+!#z^'!#{I&!#{{+N!sn4I!#y$+!#B<,;9!s3/:f0O4Q!uD+XQ:>Q;:O4S;;eQ;;g03FXS;<!vu$=!$/w%[Q1RO2S;=!2]I3!sD&wO2S;>Q1xO3S;?!sG528O2S;@Q2@O3S;A!sh6YO2S;B!$1u%WO1O3S;C!so6BO2S;D!$37E!/L2,S;E!sw%FQ5~O2S;GO2S;HO2S;IO2p+06PQ;<Q;?Q;Ip+06<!s4$AQ;Hp+05o!s4$CQ;!$p_$!s4$FQ5~p+05nQ1Q!#uk$O4!$5Q-;=Q1SQ!#iG'[!#iGbW!s@&;EQ!#iG-X!#iG';1!#iGH;JQ9F!$h72;>!t|&;JQ9GQ1mO1S;K!sL4@!sL,8zQ9CO1S;L!sL4B!sL1SO1S;M!sL4D!sL1TO1S;N!sL&5~O!$6e'S;OeQ;Oeg03G3Q;J!xt&zQ6N!#k8$H;S;PO2S;QQ!&jT$;PQ1PQ9FO4Q2zQ!s=0vQ;K!s=6bQ;L!s=6XQ;M!s=52AQ;NO4Q2{Q;Q!w4/S;RO3S;SeS;TQ;SQ;!&Fb$nQ2H!#h]$!$P/R!s%~Q12Q2!$oq?!s$eS;UO1S;VO2S;WO2S;X!xm$!%-t&2?O2S;YQ2HQ2?Q!sM%ZO2S;[!sM&4G!vX$!|#&6!xz$\O2S;]!sG&3yQ2!-`-,!si%^O2S;_!t8/!|6%2S;`Q2H!#5H$2OO2S;aO2S;b!tc08bO2S;cQ2HQ8!/SB$2Q;!2-8$;dO2S;eO2S;f!u?1!}@$Y!#3n$!/2:$!s8'!$21$;hO2S;i!t71!tv$j!t7$^Q!t&%kO2S;l!#4P%mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sQ;<Q3nQ;W!#hK;K!#hK6!$1c9!#oH\pQ:OO7S;t!$#XIn!&m0+!wv%u!#Dp&;v!$1>H!$1;'f1Q:TO2S;w!#m{$!sv%x!#Lk3@f0Q3n!v5:O4S;yQ;<Q;[Q;r!s/$YQ;Z!vLy!v9@80Q7y!#uh,9p!#i2,!#m&B!$+@'!#Hs+>O2O3S;!$[-&!v{RQ2RQ4Pf0O2f!%54%2IQ29f1!t#$S;{!#hI,!w/0l!#gz$+04O!z?~!z?/!#L/E!#v@'!vqK;zQ6EQ!z[+!zXU2Rf0!0%S%Q2HQ;{!z]$!vQ8!w0$!vT$O2!v[;O4S;|!z\$]Q;qQ;<Q4GQ;\!~[24!/bW'p+040!wF~!wFR!$ij%HO2!wNR!#36%D!wNa!tG$2!#3+$62!wM:4G!v[>O4S;}!wF$_Q;pQ;<Q3yQ;^!#6{2!$=t07!wG~!wGM{!{g2S;~!wB+!#6rV!$6c$!01n%<0Q!#6p:y!v&?O4S<1!vn$bQ;!#H-$`Q;a!#6u~!#6u9!#|?$!#6u9!$DJJ!#65,H!$DG%f1O2Q!$D76f0!#?m%ZQ2O!#KC$Zp+06!}e~!}eP!'6g+O!}e+S<2!v4-<2!yLVHf0!2=0'Hf1!ur%!v;9!#C:%Z!v;=O4S<3!yL$fQ;n!s/$cQ;eg03ICS<4Q8`O1S<5!#BJ&aO2S<6Q<4Q42O1S<7!s?&43O2S<8g03IhS<9!-@l'<:!sG&5[!#;B'!s?%;!s?'b!#|i0S<<Q<!$>=+!sT&=Q3yQ!sZ+1e!sZ3>g03JY!#Ou$AO2S<?!$[^%2I!s7$!t;'|O2S<@!sb1Ag03KJS<BQ1b!#E=$<C!$'|%1bO2S<D!tE'cO!'5K'!td$E!so1F!sN'!s\$GQ5~g03L2S<H!t$%f1O3pB0000i2K2Ha!xJ$KS<IQ!sS$Q<;!x5-KS<JQ!tb%3jO2S<KQ!tW+3j!tW+3k!v%3L!st'!tD$3j!tD,!t>'M!sH&!ss&!sh/!sF$NQ<9!#M~$!u\$OQ3n!wB-{!t?3PQ<9!-CF'<Q!w1'kO2!s\,5m!s\3R!uS&4KO2S<S!uS,4K!uS+4L!s\3T!uS04K!uS5U!uS0!sh0!sF$V!t|$!-PK%<W!tn'?!t|0B!tF3X!s\$!-P3%<Y!sN'F!s\0G!s\3Z!uZ&5DO2S<[!uZ,5D!uZ+5}!s\3\!uZ05D!uZ5]!uZ0!sh0!sF$^!tF&2UO2S<_!tF,2U!tF+2V!tF3`!tF02U!tF5a!tF0!sh0!sF$b!vD$!-K/%<c!tn'^!vD0g!tF3d!#rg7!#rp81!$$:7ZQ1CQ8~O2!s7'`Q7\O!$#@'<e!sX&!s/~!s/j!uJ3|O2S<f!$%{,_!uM-!#~|&!s/,!tKY!snJ!$$/h!$$+8!$X=/3Q7fO4!$XD+!%7M,6O2S<hf6!%8[,!s2-O4f1!sx86!se&5O2S<i!s[3!#>@B!#PAFp!#=v'j!#~5B!$&-V!$`+%7O2S<k!$&9/O6S<l!tAC!%68[!tG'qO2S<m!$GD$<!#tx$!s?$2!wW$o!#Cy&!swF<o!$[f$<pQ7yQ<m!#Gt+<q!u=~!%8J-tO2S<r!%8:$<s!s-&t!t]$!u@I!u2&s!u2-u!u2w!tc&m!tcIn!tc4v!tcZ!#Fq9!%2qB!v5%!$Dj'S<w!%/y_!wS+S<xQ!%2\$!uFr@!vpG!uF-y!uFa!x6'S<zQ!%1~$!uFrD!yeG!uF-{!uFa!z%'S<|Q8FO7S<}!$e?[<|!$g/:>O6S<~!t#\!$o%<?O6S=0!$gAx!#8d$!{$,=!%5V;@O6S=2!tT~!z6-=3!tT;AO6!tQE!ysAk!$9f0=4!#]-H!#<-%!$Yv'pO3S=5!sl+6!$9H4!$9PZi2L4__x!%7p$Li2M4__x!%7p$M!#Sm%B!$9lEB012Gi2N4__p9!s4$Ni2O5__p1!#GO$O!#FNS9u!$&X$f3!%^Z$!$:N'=7!%8a+6!$Zw$=8f7!#R-$8Qf6!#U\$!%7v,6!%5C$=9!%8W$8!%7s'8!$lV$=:Q=9!s\-8W!sJ1!t1$;Q8!2ql%!%7\/:!$lR%!%891:O2S=<!%7c$!%7`0f:!$R}$!sX,=<!%7J$!sN&A!u/,:!u/&=!%1p$!%8,2==O2fBO!$nK2;!$nK&D!s?%:tf!'n,+2If?O2S=>fH!tL&>fJO!2}'$Cf>!%kR,!#R9%_f=f>O2!#Kg0!s+h!$>=<L!s+$M!#ZS$!s+$!%8yG!s+$N!s+$Of0Q3qQ3~Q48!$>dPn!$'t7nO1!$'t$S=!/v7,fDfHp!1PN&_p+01`p+03fp+04:p+04>p+04Bp+04Fp+04Jp+04^fLOM!#\]$i2P8__sat209!s8$Pi2Q!s8&1!$^W$Qi2R!s8'!$6O$Ri2S!s8'!$4U$Si2T!s8'!#]_$Ti2U!s8'!'YB$Ui2V!s8'!~x%Vi2W!s8'!#3+$Wi2X!s8'!$Y^$Xi2Y!s8'!#^[$Yi2Z!s8'!u&%Zi2[!s8&2!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8'!u&%`i2a!s8'!u&%ai2b5cstr!tI%bi2c4cstr!s4$!$TW/!#3j5!#S=4:h!#S5,!#Q',3`O2S=@!#SI%!#P|%!#Oe+!#O#H!s6$<!%_m/O4!%$L-!#Nh97!s65eQ1Cf7O2S=A!sk$7!s_0<if7!s|-!s2-S=B!#ODF!#MTD!#:^F!#Jx$1Q3zO1O2S=C!#:`'D!t,`!#L,%pQ=CO3Q7q!#NU0WO2S=E!#NJ&:O2O3S=F!tI+G!#Bk]>!#?y[!#G}B!#>&'=FO3Q!#pa-S=H!tDE!#??J=5!$%W,dO2S=I!t5+JO!$QXbL!#>v$i2d4__x!sR%d!s+$!#?+&!}?>!#9w$2!#>'2K!#:S%!{R$L!$B'%1_f3f8O2Q1_f6!sA%M!%rJ%!#;_$9O2f:!$hv$<!#<e%4Q1_f8!%N;$!#|%&!tB%7!#;;-HQ=M!v9$!#:cod!s+$!#:i%f0Q41Q4M!&0`+[O1O1S=NQ45Q43!#:+-[!#:+7!+a2%S=OO1S=!/S3,f5fGfKp+03op+043f9O?!x#$!#o@'Q;<Q;iQ;m!s/$gQ;h!$cSJ!$^C,!$]{CQ!$],~!$],~!$],z!$\X,9o!#I,d!|c0B!$[W`!$[F=:t!#Ccu!$Zzw[O1f5p+01Kp+01Lp+01Mp+03Sp+03gp+03k!{|$f9OD!{w/!$Q9_p!#6sH!#{<-1c!#{<+=Q!$QnG!%,,$!#4R/f!$=Q%=R!w6/!$oY'[O1f9O2S=S!~Z6lQ5~!s/$jQ;k!$,812H!$Tu+!#4B%TQ2VO2Q=T!&i2$!$=K~!$=K,Q!$18P!#:d'!#~xT;!#~q'!#8C/!$5X12IQ=T!u};O4Q1QO4S=U!$N%+!$N,'!#N3%g03LVS=V!$N/%\!$N/bX!s@&8bQ!$N/-Y!$N/'8^!$N/H=WQ9BO2S=X!#u\$=XQ;V!#Pa&!$D>'=VQ=WQ9CO2S=!3@X$Q=Y!sO>DO2S=Z!sO&ZQ62!sO;EO2S=[!sO&[!sx>SO2S=\!sO&\!$'r&!sO6TO2S=!++Z%=]!xD$!sO9UO2S=^!sO&^!}P%!sO8_O2S=_!sO&_!sx'!$Ol-!s$%S=`eQ=`eg03MZQ=WQ2zQ6N!+&J$O2S=aQ6P!+&X%9BQ;VO4S=!x,$!s@0C!s@&c!s@4DQ62O4S=d!s@4E!sZ&e!s@4SQ2OO4S=f!s@4TQ;dO4S=g!s@4UQ1cO4S=h!s@4_!sZ&iQ2{Q=aO1S=j!yu3S=kO2S=leQ=l!#3#$eQ5~eg03Nc!{d&]!{dcY!s@'!$YY@!'Fy,!|40Z!%`-4!sQ$!|@HQ=jO2S=meS=nQ=mQ;<g03OlS=o!$]H%\!u\&^!u\cZ!u\7=P!uC2[!uC+=T!~QJpQ6Pg03Q4S=qQ2xg03R:S=rQ!%_:$1!0}%$!4Qp$=sO3S=tQ2}O4S=uO4S=vQ1IQ!ud-!su$Q!sp$Q=r!%_,&UO3S=w!s^&xO4S=y!s^BOQ1mQ!t>%z!s^&{O4S=|!s^BMQ5@Q1MQ5SO1S=}O3S=~!sf%>0O4S>1!sfB]!tF+>2!s^&3O4S>4!$RI$>5O2S>6O2S>7O2S>8Q;<!#^Z'Q1`Q74!$'b$>9!&'6$>:O2S>!#aV%Q>9Q=sO!4//$S><Q<4Q=OO1S>=!#3k&PO2S>>Q<7Q<8Q<:Q<<Q<=Q<>Q<CQ<FQ<IQ<JQ<?Q<AQ<KQ<LQ<MQ<NQ<OQ<PQ<QQ<RQ<SQ<TQ<UQ<VQ<WQ<XQ<YQ<ZQ<[Q<\Q<]Q<^Q<_Q<`Q<aQ!$,h$!u++?!tV&74O2S>@!$,k+>9!$,k1>AQ<cQ!$,q,Q1!#O%0!#>A2!#X[<5!$$\$5!#W?,>Bf!sX7<i!sL/!sX1C!$%E+j!s@/O4O4S>D!#?fB!#VyV!#k`-!#V`$4NO2S>EQ:7O3S>!#Vf&!#X-_!t3%!%#;/!4[X&O3S>G!t239oO8S>HO8S>I!#KOC!$&G\!&Du'>J!$&L2>K!#M9C!#Cs8:0Q8;!#rG~>E!#H=&>LQ8=!#sZ~<!%0h'>M!#[rG!sz@!w'%!#sB+>N!#G8H!#sB188O3S>O!sl+P!#Q'+S>Q!#[/_!%C}?!~s,!#m]&4!%Y]$>R!$:X,f2O2S>S!#3g&T!s/%Q=KQ!#Zj'8MO2S>Uf7!#nm%Lf9!s0+;!#Zb'6!#nw66!#77%V!#ZlBS>W!#QoEL!#Qu4!#m|+M!#QQ:71O1Q>9f2fKp+04Ep+04Mp+04afOO>!#Jf,P!s+$Q!s+$R!s+$!#N}$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$ai2e!#j`&!#lR$e!s+$b!s+$cg03S@S>XQ74!$Ik$>Y!%,E+2AQ2IO3S>ZO1S>!&+]%Q74Q1_!%A5%!#;U$!s_%\O2Q5{!s6,]!&$B+S>^g03SaS>_!sF,`!$A{&!s4$a!#HU+>!#ID%>]!+a'$!x;&S>bg03THS>c!sk,d!sk$!tv$2S>!&&&$!s7$!sk%R!sk$I!sk/fg03ToS>g!sk,hQ>Z!uS&>\!ui$!sS'ig03UUS>j!sS,k!sS-]Q74!sS,lQ>\!s=&1CQ>X!$M`+>mQ!v]'!$J2$!v^,!sK-nO2Q5|!vT/oQ>_!sG-pQ!vE%<@Q2HQ5|!v=2qQ>c!sT-rQ!v-/5|!v-%!+hr$!s\-sQ>g!s\-t!uU-n!v&0uQ>j!sO-v!sO,5|p,1S!sP,wQ>n!s>%Q1Cf5Q67g03V;S>xg03VaS>y!xf'O2Q>aeS>zO1S>{Q!%':-!sD$S>|f=Q!sE%}!y8+f8O2S>~Q2Hf8!sO'?0!#rZ;!#rQ;!%H,'`O3S?1!s=&=@g03WBS?2!$wx$Wk!sk$AO2S?3Q7\O3S?4!#H6%!#rt0S?5!#AB1!#A6&!#@x1k!&T8/2!sS2!&Sk5fO4O4S?6!s,%7!$\hy!#qz+hO2S?!$5:'?9!%q?$?:!#;$B!#?km6FQ7qQ6[!#?[+?;!#;XH>F!#s&'g03XTS?<!sw&9nO3Q?8O3S?=!#\0'S?>!uMC!#@}[8;!#reF>EQ7{!#re2??!#?7D!#>bJ!%;81=sO2!t=&!%dX'?@O8S?AO8O8S?B!#hrc!#>Y5!}s'3O2f4O2S?CQ>Z!#rX+?D!#3}&R!#5v'f!~8$Ef5O2S?F!#3g&Q=7Q!&Av&8K!#r:05!#>V01_f5!#NN+!t8'G!#>J/?H!s5/!#>P?!#r/+3yQ2Hf;!~u&If;!#T~,Qp+06mO1f<f2fAfGp+04IfKO;S?J!va$!#a~%i2f2H!$$U$fi2g2H!w,%gi2h2!$$m%hi2i2q!s2%ii2j2H!sb%ji2k2H!#=f$ki2l2H!wc%l!sh'm2H!$&2$m!s+$0i2n1q!s1$ni2o2H!#cW$oi2p2H!$'#$pi2q2H!$'E$q!tc'r1H!s1$!3S7%!#Re':=Q=pQ9HO2S?K!$3n&!#R_$?K!w7,O2S?Leg03Y7S?MQ=pQ=tO2S?NeQ2xp-0Q6S!#TG&uO3g03Z<S?O!#Th/L!sG-S?PO4Q!so%?PO2!&l',101S?QeQ=veQ;<Q=yQ>7Q;<Q>@!te&!we+5U!tk&!#iDa!&1&,!#6VE!%zz'!#i$O!&1=&Q1_f!'$k$!#i%9!$rI19!#k~o!$qX,!#3lN5U!#3l3!usP<0!}x&!wz-!us9y!us?!zx9FO2S?R!vq&!zx'R!t7,O2e!z#&=wO2!zm5xO3Q!zh;xO3S?S!zh,S!zh3eQ=yeS?T!zh$|Q>6!#\Q3!$ky%?U!#L@$?VO2S?W!tv'U!#\Q,?XQ>=Q!#\>~!#\>9!tq'!$fF&71O2S?Z!#\>+?U!#\>1?[!#\>Q!#Zq~!#Zq$<rQ:YO3S?!&Y`3>HO8S?]!s6,!#SB~!#SB33!%l7$?^O2Q!#S+'!#Qk~1O1Q?U!#Qk~!#QkO!s+$!#Q_/Q>XQ71!#<^%_!#Me'!zF$!#QD-!sI'`!#QD%!s6'a!#Mn,?bQ>_!sA,cQ!#Q4-?a!#Q4$?a!#Mu0?dQ>c!s[,e!#Mt/!s[%R!s[$!#Mt-?fQ>g!s[,g!#MJ+?`!#Ms-?hQ>j!sN,i!sN-aQ71!sN,jQ?`!s=&1CQ>mQ>oQ>pQ>qQ>rQ>sQ>tQ>uQ>vQ!#NC0Q>{Q>|Q>}Q!#M>=!#L+3!#fH64Q7j!&y41?k!&Ac5!#Kr$!}vC!#Jp[!#J&J?\Q7qQ!#Id/l!#Id~!#IdE<rQ7w!#Id3m!#4&,!#HU$!#HRu?CQ!#H5'!#`0$@O2Q!#H$9O!#H$&!#GV0!#GSVnQ?If;!#V;$!#GD6]fKO;!uP$!#=K%!s+$!,:C$g!s+$!,9p$i!s+$j!s+$k!s+$l!sJ-!#Fi%!s+$n!s+$o!s+$!&[w$q!sz-!#FM9OO2S?n!#FM1n!#FM0o!#>V'zO2S?p!#>Y4{!#>Y={O3S?q!#>Y+q!#FC4reQ=|eQ;<Q>1Q>5Q;<Q?Z!t[%!v_$=}!#F>~!#F>;Z!#F>e@!#F><!%I^'M!#F9pt!#S#X}!#F9`;w!#F9'!wu+!un9n!un:!z_9MO2S?s!vg&!z_'s!t2,!#F4,~!#F45>0!zY=>0O3S?t!zY,t!#F44>1eS?u!zY$4!$8d%!tp%2tO2S?v!t`&2s!#Ev-w!#Ev<9!5A>'?x!sp'o!%$v-2s!#Dq2y!#FT~!#Es~!#EsU>EQ:{O3S?z!#Es8{!#Es~!#Es=4!%n}$?|!#Es~!#Es22sfA!#Es~!#Esc2o!#CC%}!#Es+2o!#Es/!sI+~!#Es$!s6'@0!#Es,@1Q>_!sA,2!#Es/@0!#Es$@0!#Es0@3Q>c!s[,4!#Es/!s[%R!s[$!#Es-@5Q>g!s[,6!#EK,~!#Es-@7Q>j!sN,8!sN,@0Q2o!sN,9Q?~!s=&!#Es~!#ivD!#E,~!#E,$z!#E,2@!tA,!#dmw!#CA-?|!#C:-!#cFTQ!#bf0!s+$!#BK~!#BK7]O2S@;!#BK0@;!#BK/@<!#:m&>!s5$=!#:p43!#:p=3O3S@>!#:p'@>!#BK3@?eQ>4e!%o[/g03[@!sw/!$Bt$!sz$O2S@@Q=uQ2zQ@@Q=x!s/'{!s/&>0!s/'3Q2{Q@@!%jp/@AO4S@BeQ@BQ8lQ6NQ6NQ;PQ1CO2S@CQ65O2S@DQ@DQ6NQ!s7$p-0f0!sM+p-0f1g03\IS@E!'$c%6PQ1=Q65!%~D+!$?5$d!$?5b`Q!$AkGa!$Ak+S@F!$?Q/a!$An4!sT$S@G!$?`Gf1O2f0O2O1f2O4O2i2s1yi2t1si2u1kn200112s00012112t12ui2v1ai2w1n!sD&v!sD's12w!|l$vS@HQ6P!v~%Q6P!vy%!$@[$O4!&%k+S@I!x;$D!sS7FQ5yO4Q59O4S@J!sN=O!s{4K!sS=MQ5@O4Q55O4S@L!sN=]!s{4M!tx?2n!tx+N!zT$DO1S@OO3S@PO3S@QO3S@RO3S@SO3S@Tg03]NS@U!yw&1n!xq$9Q1`Q29Q3}!#pq'2S@V!#CF$@WQ1eO2!s@/XQ>:!&xG'2D!t|+1S@Yg03^YS@Z!,Y^%@YO2S@[!$V[%!#BG2!#VR%!#8B'!#Av@\Q7yQ!,\DD2!,j#+!u&+!&s=1@\Q>X!%Rb1@]!$/D+1d!$/D$@^O1S@_!s<'!sV+_Q3BQ1d!v7%5{!sp3`!#>2-aQ>_!sG3bQ<E!#>8,`!#>8%`!sE$!#=[+cQ>c!sa3dQ2H!tn&2S@!#>I&1d!sl&RQ@`!#>I1fQ>g!sl3gQ@^!uL'e!#>O/hQ>j!sT3i!sT,@!5wV+!sZ,jQ1e!sC'CQ!$38$!s`%kQ!v\+!$2z'1dQ>9!$2o'!sN%l!vP/mQ!$2j$!sA%n!vJ1l!vJ&l!vJ2oQ!$2Z$!s[%pQ!v90l!v9&l!v92qQ!$2J$!s[%r!u],>9!v30sQ!$2E$!sN%t!v,-l!$2E-@uQ>9!s=&!v#%!|S+v!v#,@V!v#,@W!v#%!sN+w!v#/xQ>_!sA,y!v#1w!v#&w!v#2zQ>c!s[,{!v#1!+74%@w!v#2|Q>g!s[,}!uW-W!v#0~Q>j!sN+A0!sN-wQ@V!sN+A1Q@W!s=&!#D]Tf=Q67Q>xQ!$2k$!uU%Q<EeSA2O1SA3Q1IQ!$2B&!tX%4O2SA5fEQ!sH%6!vF+f@!vE$f@!sm&SA7fM!sL&8!sL,H!sL%H!sL+9!$~mD1!%S/957O2SA:!%#+<!$3b'aO3SA;Q?4O3SA<!$3>/!t#76]O2SA=!%Qd,!s/%_!t#3:hO3SA>Q!$4:&!$4<3O3SA?!#g87!#fd+!#gN4=Af8!$4J,!s2:!%$I3!s+/<h!si<!$5M-3!sg7eQ1Cf8O2SA@!$On/!tV<O4SAA!$5fY!$};C!$OW$OO2SABQ6EQ!$NI'SACO7SAD!#KmY!$5fV>G!$5f2AE!#^[I!%Nv$u!xM$!$3q%6\!%&$-!$5w$>GQ>JO3QABO3SAF!#M2+A!%%zZ!#XyF!w&$5vO2SAH!#>4'!s^?AH!wQ0O7SAI!wNZ!v`L!vZ':7!vU87pO3QAHO3SAJ!vU-K!vU~!vU$11Q19O1O2SAL!zX+MQ8B!$91D!v0b=E!u}69nO3QALO3SAN!u}-O!tZC!$WJ]4O2SAP!$WE2AQ!tAC!yxAPQ!'Yt8!wuV>O!#aG+7p!$TM$AR!{OH!s[%AR!}c&!#b5'O!su'!~6$>J!w>%6!%9`$!{{,SO8SAT!$UQ%AUO!%1`e!s+$di2x4__x!'ZB$x!#XFA!s%0If8Q2Hf7!#=g%VO2SAWQ@^!$>D+AX!#_a&9!$U$$3|O2SAY!#I\+!#B6'f!xj$Zf9!#B+,A[QA5Q!sk+1_f8Q5y!s[/5O2SA\f:O2SA]!#Yz'!%Ft$=O2!sb+f:!sZ,6O2SA^f;O2SA_!sZ,!sM$9!%4/0!sc,!+3j+I!#Xl$f8!$2'$A`Q1_f!$gc%Aa!#Y3'Aa!u[1!sN$Q29f:!%4i$!sB'!s$%SAb!t@%!s+5SAc!sA;!#f\E!%4/-x!#\d-f0Q2HfK!x&&d!#B3%=O2SAef=fDfK!$A:17>O1f>fEfLf4fCf3fJf2fQfXf\OBSAf!#Nk,!#]Y/i2y3H!%FL%yi2z3H!%EW%zi2{2r!$@<${i2|2q!s2%|i2}3H!%EF%}i2~3H!%Ee%~i303H!%F+$3!sx%zi313H!%Fc$31i322r1!s2$2i332q!s2%3i343H!%GB$34i353H!%Ga$35i363H!%H$$3!|H%yi372H9!s8$!tE%!#_fr:Q!#[tC_!#[tb[!#[tH\!$va9\!#[q4\!$vaKSAg!'9M8O2SAheQ!s&'8lQ@DQ@HQ@JQ@SQ!#X0+!uD'3|Q74Q59Q:Jg03`4SAi!#WI%:JO2SAj!#WImF!#WIM2A!#WD3Ak!%3QG!$je:9!#91F:8Q6!%DM%!&c1R:!$t~&::!u4$!&b}A!z^>Ag!$BL$Al!'4@-O2SAmeQ!s&&SAn!xK-KQ@R!xK-|!#]U0p!#];,A!#yu%ApQ1{!#]U/AqQ?V!#]U'@Yg03aNSArQ@[Q@\!$`'&!sc%s!#Te'!$`',1d!sy%!'<'&!sP$t!#9a-u!$`'&!sB%v!#Th/At!#Th$At!#Th0Aw!$`3&!s\%x!#Ti/!s\%RQAt!#Ti0Ay!$`3&!s\%z!#Zx,{!#Tj-A{!$`3&!sO%|!sO,At!$`3/A}Q1{!s>%Q!#Zn%!#[P%A~!#Zn,!#^F,?U!$<A'!sN$B!#uL-B1!$<A%!sA%2!v'0B!#uL%B0!v'1B3!$<A%!s[%4!v&0!s[%RQB!#uL1B5!$<A%!s[%6!uX,?U!v%/B7!$<A%!sN%8!sN,B0!$<A-B9Q?U!s=&!v#%!yl'B:!v#,Ao!v#,Ap!v#%!sN+;!v#/<Q>_!sA,=!v#1;!v#&;!v#2>Q>c!s[,?!v#1;!v#&;!v#2@Q>g!s[,A!xY-p!v#0BQ>j!sN,C!v#-;QA!#xM+BDQAp!s=&!#xMUA3QA5QA6QA7QA8Q!#YSI1!#YY+g03biSBE!#X72<fO3!#XT2A:!sF,=@O3SBF!#XR&!#YE&?4!#YN/8}!&-X'!#ZU'A>!sI'aQ?2!s[$3Q:eO3SBG!#:I,7]O2!#ZM:8{O2SBH!sw'!#ZV4!tt'A:O3!#ZJ>!$BYE:!#Xy5:O2f:!#Xj,:!#ZB/!#[#6A@!sW;f:Q<i!#ZzA=A!sd<!#ZzH9O2SBI!tE3h!u13O4!$0lY!#~@J!#PN$3zO2SBJ!#R&26F!#W>&M!$8W$!#P{$rO2SBK!#M{+8SBL!#U9Y8DQAC!#TT~!#[@3BJ!$EM$!#[@&!#[#-BM!tWC!#YY~!#YY,BJQ:Y!tn&!#Y@,BN!w,ZAMQ8F!w,~!w,%!yW%!#XB-B!#XBC!#WIaBK!#aD/SBP!su+!#UJ&O!%V-b!#UK/!#UC$i384__x9pB0138i395__x!%wY$39!#U`N!s%$!$/7&f5Q!$l`':O2f6!#<>+!%v9%Hf9!#:]%Q!#TR,Q29Q8T!#S<1\f;!se0!#Q^%:O2SBRQ2Hf:!#<j%!#U}/9!$Ly$1_QA^f<!sg7;O2f@!#Uw-;!#Uw+7O2SBSf=!s^/!#U^&!#Ut5=Q2I!&~#&f<!#V%6:!#Ut$BTQ1_f!$03$SBU!#V%'BU!uk1!sN$Q29f<!%cL$!#V%0!tJ%!s+\!#V/S38!s+$9!#V;1AdQAef7!#V%$f6!$Ot+!#U~,<!#V$0p+025f\OF!#K5-!s+$!$4]-y!s+$z!s+${!s+$|!s+$}!s+$~p!#US,!s2$!#UF%!s+$!#U9%!s+$!|$$!#U'&p!#T}~!#T}=Ag!'M;8O2SBVeQ!s&'!#MD+LQ@Q!#MD'!vs$3oQ!'LS$:bg03cU!#Ra&b!$PB&!#R^g!}x$3DO2SBW!#RiM3D!'Yz8Q!#RfX[!#RfGZQBW!$O6%!'RxQ:]!#Rf&\!u1$!'RlF!xLBMO2!'=I-O2SBXeQ!s&&SBY!xJ-MQ@P!#Rh,nQ@XQ2t!#R5,Q@Z!#R0%@]Q@aQ@bQ@cQ@dQ@fQ@gQ@hQ@iQ!$'A4!$N5&BZ!#LP+2!#LP,2s!$Ew'!sN%[!#LP-\!$Ew%!sA%]!#LP0!%Z:%B[!#LP1^!$Ew%!s[%_!#LP0!&]-%B[!#LP1`!$Ew%!s[%a!#L$+2s!#LP/b!$Ew%!sN%c!#LP,[!$Ew-BdQ2s!s=&1CQ@vQ@xQ@yQ@zQ@{Q@|Q@}Q@~QA0Q!$$j`!#LzY!#}D,!#zqD!#yrD!#w\D!#v6~!#v61{!#C[5e!#@A+U!#@7r!#?rMAWQ!#mM62nO2Q!#m9,!#jsxQ!#i~<!s+$!#:z~!#:z~!#:z;]!#:z9feQ!s&'!#5V+NQ@O!#fe8!'Dg$:JQAiQAjQ!#d|a}!#9<G|!#d|[;!%$Y%Q:~!#d|^Al!'Ct-O2SBgeQ!s&';3!vT%O2O6SBh!'C5/doSBi!sz&Ag!$DZ%@IQ@TO3SBjO3SBkeQBkQ67Q6:!$DO$BlQBjO2SBmQ1JQBlg03f5SBnQ2Yg03g<SBoQ9@Q6IQ2zQ2x!s/,2}!s/<6IQ2{Q2xO1O3SBp!#X[&SBqQ2zQ1?Q;PO1Q79Q;P!'}l,Br!sD6M!#n?%!s<&!sJ8V!sJF`!#Y}$!s<&!#ng0SBsg03hNSBtQ2]Q;RQ=k!#ow&!#pvZ\Q!#pvG]!#pv9]!#pv4]!#pv>O2Q@AO5SBuO7Q!xX%vdQBvg03iZSBwp,2fxQ2YQ!x<%BqQBs!u_&@Ap+06a!ua]]!uaI^!ua:^!ua5^!ua?SBxQ8r!#sZ$Q2!-5a%6_Q2_g03jeSByQ9GQ7AO1SBzQ2zQ;PQ8z!$Kf%z!z1&7F!s4+;L!sK,54!s=+8zQ55!s406!s407!s408!su,N!s=,!x5'!z?$!sF3;M!sO,8~!st/90!s401!s402!s403!s40!u4,!t',yQ9]Q;K!w;%!sN&!u2,9F!s=-9!s=,\!sn'K!sF-<!t;0=!s40>!s40?!s40@!s40AO!xI$!}=$3!s$]SB{!s,%|Q2{g03knSB}!#9d$9_O1SB~Q!%tU$!%vJ'!%v9'!%v$'!%uo'!%u^'!%uM'!%u<'=iQ!%uE13\Q;d!'GH$!s=0!#H|%!sB8`!s=854!s=95!s=96!s=97!s=98!s=99!s=86]!s=88{!s=9|!s=9}!s=9~!s=890!s=9!v`992!s=93!s=9!vw99!vw99!vw99!vw99!vw99!vw99:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=%!%}H4!s$cSC0!t;$qQ=t!s/'w!s/'z!s/'!}]%qQ>2Q2{Q=q!$dx/C1Q2{!$em%=qO2O1SC!sN+Q!$f0$@DQ;PO2SC3Q6P!s4%Q@NQ9`!ub%!s=0M!+VY+!sB4LQ9V!s=6K!sY>JQ9M!s=6I!sY/{QC3!#?U1C4O9SC5Q;:!#D-&7Q6Ng03m4SC6Q6:!']b$2SC7Q6PQ!s9,Q!s[$O4SC8O2Q1JQC7g03n=SC9!#=r+6I!#=u%!#@\4Bx!#>f&C:Q!'^q&8QC8O3dQ6Jg03o>SC;Q16f0O1Q1!4U7$!'Wd%6f2O1f1f0!'bZ'6Tf3!/Du$Tf3!+gb$SC<!#M^%!sI+!'8b$!s/$0O2!sc&6f3O1!sA$!#Tc&C=QC!'_d$6f4O1!t$$!sB&g03o\!/BN%3f0n20!$lM&12!s-%0i3:2b2pB013:i3;2b1!s2$;pB012wSC>Q!uM4C=pB113:!s+$;pB1!sO$?f0Q1<Q2^Q1SQ2]O1SC@!/AE&]!w;%!uM$!sK%!uO$Q1<QC@O2O3d!/3#%rSCAf6f5f4f3f2Q:GQBlQBj!s+$!#Hn&!$76$b!$76b^Q!#B[G_!#B[9_!sr'!#B[+_!$76LCBf0O3i3<1l!w5$<SCCf1QBn!zL6C:O7f0O6ON!+q--g040@SCDQCBg041ESCEQC5O1SCFf!,A]&wQ1JQ2xQ!7FS$42ISCGg043QQ;Rg044YO2SCHQCF!#}U$}O3SC!'_W&!+oB'!/|`%SCJ!#T{,0!tP%5\SC!,Tl&`QCBQC5O4!+rp:!0$3%6!0#h$SCL!+rp,!'`j$!uA$6`SCM!uA&NO2O1g047bSCOQCB!se$g048iSCP!sJ&QO3!+sO%!#l;&!+pv%!+tS-CD!yM&c!yMc_!yMI`!yM:`!yM5`!yMNRQ!xM0!wt5!4%\%SCS!wt2Q!wo+aQCR!wo@!4,&%6!4+_$SCT!wo5RQ!wb%QCOQCR!s|&!wP9!+x{Fd!t@&b!t@&U!+x{-B!s@,!+x{4@GO1O3SCV!s?-d!s?$F!s?%W!s?-!+x;&`!sA%X!sA-hQ7GO3SCY!tt$!+x;?f!+x;9CZ!#sV&O!,lG/!z?1e!z?ca!z?Ib!z?:b!z?5b!z?N[!z?C!-K'%SC\!z?<cQC[!z?@!-NQ%6!-N-$SC]!z?5[!z?/[!s|&!z?3!w?0f!w?cb!w?Ic!w?:c!w?5c!w?N^QCFf1!w?51K!#?$$!wE&!0,,%SC_!wE<dQC^!wE@!00S%6!000$SC`!wE+1!wE'^!wE/!sS&!wE2!~VGh!t8&f!t8&a!~V4f!,+SBeO1O1SC!,'a$Cc!~e3!wsBe!ws,SCd!sj%e!#385!sA&f!vg$!#3&Ej!#3&:g!#3&7!zc+h!zccd!s@&Cd!z;0e!z;+Cb!z/JhQCFf3!z/86!z/-!-O:%SCi!z/<g!uS&i!uSce!}8If!}8:f!}85f!}8Nj!|C@!-Tt%6!-TQ$SCk!{1+4!|C'j!|C/j!sS%!|C3!w357!w3-!00p%SCl!w3<h!w3&j!w3cf!w3Ig!w3:g!w35g!w3Nm!w3@!06R%6!06/$SCn!w3+5!w3'm!w3/m!sS%!w30!#4NFl!t6&j!t6&o!#4N3j!#4NB!7zG&3SCp!#4KQi!vy,!sg%q!#4H5h!sA%r!#4HJnf1O2SCs!#4K6t!#4K7!zN29!zN$CsO3SCu!zE<k!zE&m!zEci!zEIj!zE:j!zE5j!zENv!zE@!-Yn%6!-YK$SCw!y5+8!zE'v!zE/v!sS%!zE1!vT/l!vT&n!vTcj!vTIk!vT:k!vT5k!vTNx!vT@!0:R%6!0:/$SCy!vT+9!vT'x!vT/!}@&!vT-!}qF70!t4&n!t4&z!}q4n!}qC!-W{$C{!|p%|!}tRm!#?A-}!sj%~!}w6l!sA$D0!}wJ72!#?A9D1!#?A8!yr'n!yr%70!yrcl!s@&C}!yJ0m!yJ+C{!y>ID2!y>?71!x0&o!x0%D3!x0+<Q!+;2,71!uGcm!|;7=?!{z2n!{z5n!{zMD4!{9-D4!uN%!{90!u{9!-^A%7!-]v$SD!-%A+=Q1S!#wS$D6!sH,O4SD7f!'C%$2!s{0!sa3!v^+2!v^cn!v^7!{w5o!#3s9o!vw5o!vwN8QBz!vw+8!v$&{QB!}%%D9!w#B!4OG%7!4N|$SD:!vD+>Q!vw%!4O>&!}$%ef0O1QD7QC>Q!#cz&7BQD6!#cr%7A!#cr17B!#cr'D6!#cr/!#<B&L!sM$AQ1Qg049lSD;!s7%O2dO3QD6O3Q:GQ1=QD6Q1=!u?;5!u?&!yh%SD<!u?+@f0!s?,O4i3=1bpB013=SD=f1Q7Bf0O6!s~;4!s~&2!s~&>!s~+?!#6G$!s@&O4g04:OSD?!#7BC!-]v%7!-]S$SD@!#7B27!-]mB73!#B5$SDAO3SDB!#7BP!sd&!#B8%SDCO3SDD!#7B47!#BV$DE!#7BJ!-]e9SDF!#7B2f@Q;<!}V1!ww-!u|&3!u|4!7sE$aO2SDG!v-02!v+%HO1SDIO3SDJ!s[3cO2SDK!v;F2!#:W,DLO1SDMO3SDN!sw3eO2SDO!vH&!#Fa$DP!sK3gO2SDQ!#_C$DR!sD3lO2SDSQ2pO3SDT!sD3rO2SDUQ2uO3SDV!w801KfB!#M-+77!w>5SDWO2SDXO2SDYO2SDZO2SD[O2SD\O2f0Q;<QDJQD\g04:iSD]!|o$G!#5p/5!#5pa7!#5/&DL!#5H-72!#5H'DH!#5<I^g04;GSD_QB|!xo$O2O1QDIf<Q2aO1SD`Q67!u9$IO2SDaO6QDJ!#3=&A!vQ$JQ1=!#_#$!yL+!4Y@'!~m%!si'A!vw$fA!t7$f0O6SDbi3>1ApB213>!vY$NQD[Q!vT&K!vT&D^Q!to&c!to'Mf<Q2cO1SDc!t+'MO2SDdO6QDN!to'C!to2!z`B!4Zg1!u31C!u3+c!u3'e!u--PQDZ!u-'O!u-4e!u-&!{;+f<Q2eO1SDf!t-&!{U,2SDgO6QDP!u<&!#39'!uC1!#3v&!tu1!#3f+!t|'e!t|'h!t|-RQDY!t|'Q!t|4g!t|+Q7FO1SDif<Q2gO1SDj!v,'iO2!-C3$!si%Di!#9D+i!tw/7G!tp+!#:x,DiQ7G!#:x&F!#:x1Di!#:x'7G!#:x1!uI$!~[$kf0O6!uI-TQDX!uI'S!uI4!-xr$1Q2pf<Q2lO1SDl!uA&2pO2SDmO6QDT!u9&2p!u9/2p!u9+Dm!tQ&l!vt'n!tQ-VQDW!tQ'U!tQ4r!tQ'uf<Q2rO1SDo!tQ'uO2SDpO6QDV!tQ'u!tQ0u!tQ,p!tQ&r!tQ'q!tQ&2wQ2~f:f1g04<Kf1Q2|Q2|Q6Jf0O5O2i3?2Hr!sl$!$N<$0SDrO!'47/O4i3@3Hms!sx$@!w;%i3A4__rc!s:$A!sf$@i3B4Hinv!s4$B!0An$n211100001012!#~M%!t6$ri3C3Hf!tI%C!sSED2HR!sR$D!sRC!#;:%!sL&0!sL-122000i3E1!}[%Ei3F5Hacc!uQ%Fi3G4Hac!uK%Gi3H4Hsok!s4$Hi3I3Hfb!s3$Ii3J3Hv!s3%Ji3K5Hpin!sk%Ki3L4Hsc!$Ny$Li3M4Hsc0!s4$M!#PZ;!-AD/!#P@$!-A'-!-@a$!-?{$!-?f$CYQ!->a6e!s/$If0O1n10213=12001021113E1112w!tX$=!x4$0i3N2W!$&b$N!$&S$J!#GQ+QO!-DF&HQ7JQ!-D2'7LQ7Tf1Q7U!+l~,!,df%!+f+,!+f>'!+fP'!+fb'!,bT,6I!,bT&XO4SDsQ9dO3SDtO3SDuO3SDvO3SDwO3SDxO3SDyQ!,Iw1Dx!+nW0NQDwQ!,@-1DvQ!,341DuQ!,2u1Dt!,2uZ:`Q:aQ!,1]\!'M0Pn!$['C!'M0~!'M0~!'M0X!v-,!,%a~!,%aX!'M08!|r$f8!-$0$DzQ!,%9~!,%9@Q!,$57:weQ!+~w/!}L$f0Q:z!+sp2DsO4eQ!+sZ2Q!+sS9DyO3O4SD{eQD{Q!+sN$!+s>FDsQ!+rC+SD|!+rA5D|O4SD}eQD}Q!+ho';XQ;sQ!+^@/!+Ve-!+RQ,!+Nm-!+HJ6Q<5Q<6!&:S6!&9i$!&9{-!&9uw!z+E!#JX$!%4A-!+:C+a!+<j/D~!sP&!s/5!sb+!%4r'7_QA:!sb,E0!sP&!s/+!st>!s/>!snk!s/~!s/8!%7H+!s$_!%8+E5!&S_$2Q>CO4f1Q>B!%5ZD!+;-D!+7vD!+64D!+4qs;Q!+4D><xQ8=!+1Ou>Q!+3B><zQ8@!tDvBQ!+2@><|Q8D!tDG<!#=zD!t099oQ!+1o]=1Q!+1T]=3Q!+0d/!+,_:!&F9kB!+,E>!s+$N!s+$!+,4Q9u!++p+4!,\4$!-=7%8Kf!$3T%!++7$N!8o}$RQAY!-=F%!+,//5!+&~$E1!+,/$!sR&=8QE1!sR'1If9!s;$:Q!++R28O2SE2f:!sQ-<!sQ$;!sQ-E2f=!sG-?!tK&8Y!++A28Zf@!t-0Q29f9!++9&B!s?%>~!++C&Ae!++C&Ae!%|8$!&J,&;!+-4$!#@a[!#@mHL!#@sL!s+$!+'cb!+'=0!+';TO!&BA-!&K_~!&K_2!&KY&!%$@@!#;#$!%L;+`!#>x,!s/$:e!+$J]6!s6&<if3!%KW1!%Im+1!sa@!s6,<h!sa$6!t>1f!+Q6<!#;~D!+#6D!'~5_!'JT\8>Q!'}U/!'|S+!%&7c!%&'B!%@t$5O2SE!$[N&1_f!#4S$1_f4!sA%4!$<`$>U!%nR$If:!#5n%3Q=M!'{o+2HQE4Q!'{]A!%&SH!'{K2!'{<0!'zk/!'zi/O!$}+0!'zg]!-jN+!#T]~!#T]~!#T]~!#T]&!'zE4!#T9~!#T9Z>~!#:4o!'z:~!'z:COC!{H/!%/gG!zsE!'y[H8GQ!'yB0Q!'y23!'u43!'oT%Q!'lY%!'j+&Q=vQ!'dS$>;Q><!'-L~!'-L9>?Q!'c1@!vo3!#9y$?kf1Q:kO4SE5!w#C!'_NE1!#9%Y>L!'^P^>M!#:M0!'[6&SE6!}wh!vn9!#Di&3!'[%$E7!&gp-:4Q1IQE3!'Z`&E3f9!#EF-4!#FC%!}a5SE8!}jS!&hM@>9f2!&hA1!&zF/!&h?~!&h?AYQ>^Q>`Q>bQ>dQ>fQ>hQ>iQ>kQ!'VF2!&e]l!#Dc2!#DZ&BF!#Dc+!'R9:E9!|M2!#Cg&!%h:7h!#Df-!s22!se1!s66jO4O4SE:!s,%;!&CcY?9Q9|O7SE!#<7C!'OfD!#Ct:7Q!'Nd/?@O8SE=!#<&U!#Cc:IQ>Sf3O2SE>!&ge+E7Q1_Q?Ef4O2SE?O!%_Q,6!#CT'3|!#CT,!#Ch&!&w|'E@!}$'A!#;rE!'Le/!'L[/!'+3$p+04IO8SEB!u[$!%G2:!&het?LeQ?NeQ!'Ip3!'B:1?WQ!'A^~!'A^;?YQ!'A'@!#:82!#:$D!'?y,!#81~!#81'!%X:%!#8-,!#7Kr?U!#7K~!#7K^?_Q?bQ?cQ?dQ?eQ?fQ?gQ?hQ?iQ!'<w|!#6g3!#Sl63Q7h!#6W1!#7>23Q!#6@$!ygC!#5vEl!#5v]m!#5v1!#5sl!#5i-?^Q!#5_58H!#5X&!#5F&!#5CP!':U+!#5>+]O!zT%!#5;~!#5;1oeQ?peQ!'8h3!'1A1?vQ!'0{=?xQ!'0K~!'0K>!#5;U{!#5;~!#5;43!'/8$EC!#5>~2s!yX%!#5>~!#5>Y}Q@1Q@2Q@3Q@4Q@5Q@6Q@7Q@8Q!'+B|!#5>,!#CjD!#4SD!''F,!#B`n!#BV/C!#3k-!#ApNQ!#AP~!#AP7@<eQ@=eQ!'%X6Q!'$Q+!%`6%IQ@T!%nf2!&xL,!%nfX@kQ@mQ@nQ@oQ@pQ@qQ@rQ@sQ@tQ!&pR1!%l7~!%l7S!#jxC=@!#MD&f!&7w4!sc2!&:N-!sZ%hQ!&ls1!&ku,ED!#>97!#=h&!&7t6<h!+l$:!s2/!#kt3=B!sQ0!&7U6=A!&7x/!t$<O4SEE!#NbY8>QACO7SEF!~=C!%osf!&ef[AMQ8@!#ZAD!&co,AS!#Y{$GO!#lmj!+j6LIf7Q!9k_$!&u=$EH!&0?0K!&0?1Zf8!$X++SEIQ1IQ=LQAVO2SEJ!%pd/7!&_3'A\f9O2SEK!#BS,Q>~f<!&00-9!sP$^f:O!&0^2>V!su%1mO2SEL!#QZ&QEL!tk1!sN$Q29f8!#o-$!&/?<SEM!#Ci7!#=WB!+k<>!&-p$!&]q0!&]g4O?SEN!x<$!%rc~!%rc~!%rc4!&Yl=!&TY@!&S~2Q!&Sy'AsQAuQAvQAwQAxQAyQAzQA{QA|Q!&QB1A~QB1QB2QB3QB4QB5QB6QB7QB8Q!&Nk1B:QB<QB=QB>QB?QB@QBAQBBQBCQ!&L<~!&L<>!#8P$!&L44A=O3!#8R+!#9R':f!#8[&!&K~3!$=$+!#9y&A;!#9y+!&KhF[!#9};?1!&KRa9!s<0BIf9!#8n,9!#9p/!'#L9!sW:f9!+4\%!'#G@!sd=!#:t@A@!sU2<i!u#3!#S9D!&Il\B!&IlG!&H]f!&GY_D!trF!&F`C!&Ei-SO!#yRf!&+V938!#;bK!s%$!&EM'!+E_+f9!$7z$!#VA-:QA4!&EC1=!/Kq+!&,2/1IQ:tQ!&Er0!&t&$@O2Q!&s:-IQBRf?!&sn3BS!&EK0!s@$;!&DU$!&rG<!#;7i!&C;,2!&C5?!&C'6p+025!#zh0!#9B,!#;F~!#;F~!&BI=!&=7~!&=7$BZQB\QB]QB^QB_QB`QBaQBbQBcQ!&:`~!&:`b!#L+,!#J/D!#Ih~!#Ih+!&9Y,!#HY~!#HY:EHQEIQ!#Gj32nO2Q!#G`,!#F8rQ!#Ee~!#Ee~!#Ee;!&8l-!&51-Q!&4e%!&4R&!%hp2!&4H:6IQ!&4+&SEOQBsQ!&0-+EPdQEPQ!&0%3!sN%!&0%0!&-0;Q!&-'%?O1SEQQ!&%['!&-'1DO1Q!&$}%ER!%2u&QB~QC0QC1Q!%ui,C4O9SESQD|!#3r%67Q!%sL3!sF$O4SET!$vI$C7Q!%sG1!u;%!%s'/ET!%s'$Q!%oA8!%lg6!sl'!%lg6QCDQCBQCEQESO1SEU!%l]7QCGQCHQEU!#F6$}O3SEVQ!%l23Q!%l,0ES!%6#1!%kk7QCM!tJ&W!%C''!%ka$QCP!s@&X!%k\ICRQ!u80EVQ!%i1B!ts5!%ho7!tk-!%ho%!tc:!$sH;!%hU0@p!%hU1!%hB$!%h/$!%gr$8eQ!%g'BC[!uf5!%dXA!uf5!%d>7!uf-!%d>%!uf4!tR'^QEU!%b&,EVQ!%aeB!tR5!%aK7!tR-!%aK%!tR2!w2=a!w24!%a1-!%`g$!%`%$!%_l$8eQ!%_3<ChQEU!%]S,EVQ!%]6?Cj!uX6!%Z`7!uX-!%Z`%!uX3!t@,!%ZC>Cm!t@6!%Wm7!t@-!%Wm%!t@0!vp=o!vp4!%WS-!%W4$!%VQ$!%V<$8eQ!%UX<EVQ!%UD?Cv!uF6!%Rn7!uF-!%Rn%!uF1!s~/lQCx!s~6!%P@7!s~-!%P@%!s~-!vD=z!vD4!%O~-!%O\$!%Nv$!%Na$8eQ!%N$DD2!u+5!%L-5D4!u+-!%J3&!u+0!sf/!%Iq2?O1SEYp!%Iq-EZ!%IqJD8QEQ!%7I$!%GH7!%G-/!t4%!%G-6EZ!%G-/@QEY!%34&?O!%G-1@!%34'EY!%G-=?Q1QQ!%G%%?!%G%$EY!%4c'EYQ!%F2$@!%F23!%Ep0@p!%Ep,Q!%Ek:!%EQ0!sZ$!%EQ-!%E/$!%DI$!%D4$8eQ!%CST!s~$!%CS-!%B|$!%B1$!%Aj-DQ!/s:$E[QDYO2SE\O2SE]O2SE^!%@C,E^Q!%@>1!%4l$ER!%>Y-QD`Q!%>G&D!%0#$!%=Q&E]!%=Q8ER!%=Q-QDcQ!%=?&!%<21E\!%<28ER!%<25QDfQ!%;q&!%:|-!u\$!%:|8ER!%:|0DO1SE_Q!%:u'E_!%:u0E_!y8,_!%77-7E!%:u6E_Q7E!zg'D!zg2E_!%:u+E!zg1!%:kMER!%:k-QDlQ!%:Y&!%:%IER!%:%-QDoQ!%9o&!%9?'!%8e4!s?$!%8^%!s2$!%8V%p!%8NGp!%8GGp!%8Ag!tl$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!%7TJ@p!%7TC8e!%7TBQ8k!$]W=!$-i3!#gA4!'h0'!$~h,E`!sP&!s/5!0Lc4!sS>!sn~!sn'!s/~!s/8!$~Gr!$Z3D!']l87sO6!#XFB!%7x~!%7x~!%7xX!0Mw,!09{N!|Y$!$be`B!08sK!,^3:Dz!04^~!04^a!04D0Bp!04D1!03z$!036$!02y$CYQ!022:!/;=w!01V%!s+$H!#5q+!%FGHO2W!tp$3O!sZ$!&J[&!sX$00!#8a$!%|tF!6=-%6!6=-;6!6=-&6!6=-B6!6=-Y6!6=-C6!6=-<6!6=-J6!6=-Kei3P2Z!#<3$Pi3Q2C!s2%Qi3R3Z9!#@1$Ri3S3Z5!s3%Si3T3Z4!sM%Ti3U3Z!#bP%Ui3V3Z!,}8$3Vi3W3Z!'_w%W!t-'X3C4!xs$3X!t5'Y3Ho!&KB$Yi3Z3Hao!s3$Z!#>0'0!#>V8i3[4Eout!sT$[!sTE\3Ein!sS$\!#?36!sS1]2Lh!sR$]!sRE^2Lp!sR$^!sRE_2Lw!sR$_!sR?!%T3$`3HC'!sS$`i3a3_H4!s3$a!uaEb3_H!#F'$b!sSEc3_H!|l%c!u6Ed3Zs!tb%d!sSEe3_H!%Q7$e!sSEf3_H!s3$3f!sSEg2_H!sR$g!veC!sL%i3h4Hsc!u0%h!#EH>!sZ/i4HRZ!sZ%i!vfEj3HB!sS%j!t/Ci3k3A!|%&ki3l3A0!s3%li3m3A0!#l5$mi3n3MZm!s3$ni3o1T!s1$oi3p4Wlb!%W:$pi3q3Ww!s3%qi3r3US!|p%r!#5iE5=!#5i$5;!#5i:5:!#5i%!sI&!#5i<!sP%!#5iT5:!#5iB59!#5i;!sc&!#5iD5?!#5iMs3L56!x:$si3t4L13!s4%t!xH+!xu<u3L88!sS$u!xu?!sS%v4L14!~5%v!{\Ew4L12!t&%w!t&Ex3L8!|_%x!sSEy4L20!t%%y!sTEz2L!t$%z!u'E{4L11!#3f${!t$E|4L12!t&%|!sTE}4L18!v]%}!sTE~2L!uX%~!u+D404L16!s4$40!t$D413L9!y7$41!sSE24L17!sT%2!sTE34L15!v]$43!sTE44L10!v/$44!sTE53L6!sS%5!sSE63L7!tV%6!sSE73L3!sS%7!sSE83L2!tU%8!sSE93L1!v[%9!sSE:3L4!xa$4:!sSE;3L4!x`%;!sS?2!sS$<2G!uV%<i4=2G1!s2$=!yn+0!s^8!%j[$ci4>3SST!sY$>!zIE?3SPB!sS$?!sSC!t-$e!sLHf!sLHg!tmE@3SSS!tm$@!sSEA3RTC!sS$A!sS?212!#:[F3!1TE%3!1TE;3!1TE&3!1TEB3!1TEY3!1TEC3!1TE<3!1TEJ3!1TEKe!yz'B2A!|6%B!zT?!w]%C2A5!sR$C!sRC!yx20!yx~!yx+D2A!|n%D!sREE2A!}z%E!yvf2!28p%2!28p;2!28p&2!28pB2!28pY2!28pC2!28p<2!28pJ2!28pKei4F3HHIpB214Fi4G3Hfl!s3$Gi4H3HKF!s3$Hi4I3HIN!wR$Ii4J4HOU!#5I$J!zNEK5Hstrm!sU$K!xcEL3H!#5x%L!sSEM3HHD!sS$M!sSEN3HPV!sS$N!sSEO2HW!sR$O!sREP2H!#63$P!sREQ3Hsp!sS$Q!{;Ci4R2H!#6_$Ri4S4HGR!vd%Si4T2MF!s2$T!tAEU3_H!#3D$U!sSEV3_H!#3E$V!~QHa!sLC!y7C!sl$b!sLHc!z'EW2Zs!u4$W!sxH!#<M~!#<M/!#Q@'bi4X2MP!tr$X!wUEY2M!yq%Y!tRHc!sLH!#?;~!#?;5Z3Hsc!u;$!#[M'!#Bj<[4El!0J8$4[i4\3Eh!s3%\!xjE]3Ew!sS%]!sS=i4^3HS3!sM$^i4_3HRZ!s3$_!t/E`2H!#4H$`!u>+0!u>;a3Had!sS$ai4b2Hw!s2$bi4c2Hl!s2$ci4d2P!#FP$di4e2P!#E[$ei4f3P1!s?%f!tdEg3P2!~=%g!v}?!sS%h3P2!us%h!sSEi3P2!~j%i!sSEj3P!#lJ$4j!y%Ek2P9!sR$k!t#El3P2!#>q$l!t#Em3P1!t$%m!sSEn3P2!w:%n!sSEo4HSPL!sT$oi4p3HA!#7#$pi4q3HDI!s3$qi4r3len!s3$ri4s1Y!s1$si4t1!#7c$ti4u2m!uG%ui4v4reg!zt%vo").
Qed.

End Walk.
End FXG.
