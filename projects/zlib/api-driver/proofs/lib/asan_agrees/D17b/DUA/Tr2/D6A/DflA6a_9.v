(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 08639082018728ea491b3a2a05edda08 *)
(*                    (ASan deflate() G4, footprint form): an lz function called from deflate()'s block part (call_lzA, over DeflBlkApiF6a.lz_contract6aF), with the callee's DKHA / DKF at the call (dkha_callA) and the re-anchor after it (unit-d       ,               ). An lz call may change build_tree's fake frame (FrameA.fake_out L), which lies outside the kit's regions Fd, so DI's BR half (anchored at the call's memory mem) cannot hold after it. The new anchor is m0 = mem with the call's bytes on fake_out (mfrA); dkha_fakeA: the kit's DKHA holds at m0 when fake_out is apart from every kit region, from their shadow and from the image (FAKEA). Kit: DflA6a_1's (               ). lz_contract6aF r3: call_lzA takes the state's window (r3's (a)) and gives (b) from FAKEA. lz_contract6aF r4: call_lzA takes W2 (at the call's ds; the input array is the call's), deflate()'s stack window's shadow (W3 on the callee's window by shrng_sub9), W4 and W5, and hands on the call's item (f). DeflStgA r2: call_lzA also gives the re-anchored memory's keep of LB outside deflate()'s frame (keep_mfrA). *)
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
Ltac2 kr_t_DflA6a_9 () := KReplay.lz_vm "#%:CI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!u>25Logic3and00C9!t@T2E17BitsLib2BR!u%g6Segs6a8s6a_segs!z>>Z!yqI1!warFdC56Stdlib6ZArith6BinInt1Z3mulC!zer>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#8p;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8\hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA6a!~=q6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#KaB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_in!w2g:!w2&A6a6dka_frK!#QJ;!xKr;BR_st_fram!#F#34Znat5Nat2Z9is_nonneg!xR<>pow_po!sN'!#IY74True00!sj<:pow!sf&K!#JA:1!#Vv;:comparison!t2>7!sL%eK!#We@2I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@!vP7!sD,!vB75Tauto8GFormula08I!uiC7!sQ'0C!su;5eKind!#]3<uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#J5<!ur%!t[F4!t[I3!wK<8B!uq&C!zZ@CZ!sT$Checker_sou!x$?bool!#eU-!sF81!t@A=!t@0C!zp<4find!vGE3!#R;qapart_ij!tg6;ZifyClasses;rew_iff_rev!#C'2Peano2lt!siB5mkrelI!#PP?0!#8`=6inj_lt!~p@1!#V=YFillWinMem5!v/$!uY,5Lists7ListDef3nth!yE=pro!#fAX3D6S@!#Ia,_free:zr_!#A?$sK!tAA1!#HI_Acells_write_other!#49E5!sJF3!{4E!#3cE7!~xI!#6>F6!#a<8or!#7D7!#;A75!sOK7!#CraA!#U2,!#Ac%!swa8zsl_SIZE!#Mz78eq_ind_r!sD86!sD%!#aT<to_na!#LJs9!#LJ$p!#G_[TreesRodBtrees_rod_clear_wr!#Glg!t-'6a3R!#THZ7RomRead<wr_ok_!#d4^!sq':!sq%reflC!#yT?;bv_unsigned!#I\qrom!sL%!#WXa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#\#s7zrh_img!#5yE2!#5y75False!#:y[3DS68ds6!#4,$!#;ei3ZRFC>!vHe8DflA6a_93FXG4Walk=!z#%!#kd$D!xD`=!#]m$!zy'!#p+UStoreOk<!tb&growsI!y7b5AsanW5ABase7alayout00!s|o6ablock00!why5FAKEA!|6t4Z!#7lX!z^9lzk!#v,;3app!t7k4ZRFo!v&g6FrameA8fak!#gI$!x&x4mfrS!#:~Y!$-e%6BR!#_4]!#`o&;d!#pLk:dsl_arrays!#A:e9TreeM!s0$tree_len!toc9dsl_pendA!sob8d!#Dt&!$01u!#eF-!#;Jwrod!{;y7in_frbA!#V%A2!#9C_7!#>^&!u9x?!#?g+_appD!t4y;!vG&_iff!#eG7!#f/$1!#KM79False_in!x4z:mfrS!sU%!|5Z!#J/&5tr_lo!skfhi!skb8tr_sde!#{#h4DS6a<ds6a!#67'!s|k;!s|$!#6B%!tyq!$-X$A!s|l:!s|$prev!szshead!tvtendA!#=a|!t%z8!}A$out!$JPe9!#9^%Lz;block!$JK'!|hU4Spec8AsanCtrl6a!sp&C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!xMg=!#:x+F6a>lz_contract6aF!#ZD<modulo!#KLU5Hoare6ret_ok!#yvq4AF!$1Ih;Trees!v1%=!#[7$tab_shz!#X%kPremA;relro_noneAC;!t$a9ShadowWrA7stk_sh!$?bc!#ND$;AFake_iface9afake_rng!#K8VLib8RunConst4ATOPC!#P5ol_to!{yv=lz_!#o@$fake!t-u7lz_live!|ZV8PropExec4getrK!$Z\C1!#`Q@4BvWf!zEc5RTlsA6RATP_A!~>srw!$-2d!#WX1!xDh!|856FAKESZ!|5V4LibA5ExecF3rng!wVc7!~u%A9s!s-$_of!sxk4n!#5fi;!#E7&A6a@!#j}1A!wau:!#4s$geo!$T9:x!#=gX!x#,7mstepsF00!~4`mks!$ASg!$_'%7s6a_rom!#[tj7bs_code!#]1<sn!$JvY9!$SK$Tac6reg_in!u&lLZ_CLOBI!#4HqDKHA00!v$=f!x8j!#_>$;fk_keep!#_A|:dkha_call!#7koF6a3DKFI!$%J96Forall!$j]h7FakeOk!#bc&kA!$,''!tC%4List2I!#9Gqb_addr!szs!$fij!#?a0;lz_w!$+F%!u$o4ablk!#DPb7ATOP_lo!{Fzshrng_sub9!twV6Common7RunDraw:atop_range!$4#59SatDivModCZ_mod!$Cj%!$E%&!#RRxdi_fakeA!$Dx9x!$1_a!#|9-eakenK!$/5:2!#?Ukshz0!#E#q!$OD%s_amem!twd!$0<%8amem_rng!t{g8RtCellsA9rt_c!s0$!vok3shz!src6StackA8!#Q$$!wfe5AUB218Ck6aStmt<ck_tabs!t&%!#glxssh_anchorA!#X=<shiftr!$>P8Z2Nat2i!$xU=div!$NP<div_mo!sd==mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!$B&@7!$Bm%!uu=max!sjB9and_morph!$8`8!$Ct$fl!smB6mkapp2!sLB3in!$E968ZifyInst7Inj_Z_Z!$DrDapp!so?@!$tW$_!$:0$_eq!vA<8max_spec!$=iJ4!$@;=3Pol!$RJ-!$^c53!$15E7!t|<?!{t%_div_pow!$T1N3!#4kkSHB!#7Wj:HIGHMEM_LO!#Gs~fake!#iYy9mfrS!$pD$!#?5xaf_back!u5z;frame_keep!v?{keep_mfrA".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Defl6_5_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_1.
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
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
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
  ltac2:(KReplay.run1z (kr_t_DflA6a_9 ()) [] "#'nKp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006LS1@f4f3f2O<g007cS1Ag008>S1Bg009?S1Cg00:SS1D!uN5;1S1E!s4$!s++!s//!s5+!s8%!ux&FO1!s$1S1G!s,%H!s@5IQ!tF4!s~'!sT6J!sT:!s/+G!sZ3!s^%Kg00;V!vI>O6S1L!vo1g00<gS1Mg00=DS1N!sW$O1!tP$!xS$OO2S1Pf4f3O;Q!vt$>cS1Q!wcJQ1@f5f4g00@4S1Rf3!xM$ANS1S!s2&BfS1T!s2&D>S1Uf3O1O?!t9%EVS1VQ!y6$F0S1Wf3O1Q1W!ts&O3Q1AQ!sG'GJS1X!sG%X!sG-VQ1=Q1N!s?%!uU'O3O2O2O2g00HgS1Yg00ICS1Z!u-$Q1@O2S1[f3O2Q!sB%`S1\!u<$J=S1]g00J]S1^Q1:f3O2O1O2!s_$O2Q!ztLQ1@g00K=S1_f8g00L?S1`f5O1f4O3Q1_f7Q!s6,f6O<!|J%!s+%f0Q1BQ1CQ1IQ1JQ1KQ!xE3Q1Pf6f5!wy$Q!wtP8f7Q1Rf6O1Q1S!s,%T!s,%Uf6!w`&!vt'W!s?%!wV6Q1X!sB%!wQ76!wQ7!twT9f8Q1Rf7!tw%!s,$T!s,%Uf7!tw47!tw>7!tw;7!tw5Q1YQ1[f7!s0&\f8Q1]Q!xz%7!xz]Q1_f<Q1`f9O1f8!xp%;!s6-f:!xp5!vKO;f:Q1Rf9!vK%!s,$T!s,%Uf9!vK4:!vK>:!vK;:!vK<:!vK+;!vK,:!vK0g00MC!uFC5flushp,2ra!uS/p,2HHO<g00NZ!si%O1f4!v>Q@f?Q1Rf>!v>%!s,$T!s,%Uf>!#4>+P3S1aQ1Cf@g00Q6S1bp,1pO!#6,$!#4r$R>S1cg00R]S1d!s8$S<S1e!vC$Rf?O1!uc$TNS1f!s:/O7!w+$!t'+U`S1g!t'-2!#9o'hQ1c!s%$d!s6%iQ!t+&S!sp%Q!t#&S!t#9VfS1j!t#'hQ!se,T!se1T!se-g00WlS1k!sj'Y7S1l!sj%!vn&1SQ1U!sX$6!sV%Z=S1m!sV$!sH$!sD'4!sD%[FS1n!sA23!sA%\bS1o!x$NAf@!sh'<g00^7S!sQ$ds!vy&!v#&!uG&!sQ'5!#3{$!#4%&!}`RBQ1`f?O1f>!}`%A!s6-f@O<f0!w7&BQ!y83!x$'!w<'RfA!w</!s5&!w{/CQ!xw,!wv/SfB!x]1B!s`6!xX:!s`0T!s`0k!s`&!xN7B!xN&Q!xI%C!x-+B!xI&Q1n!s<2!#3C$!x?ODfC!sc'<Q!x:-B!x:%!s,$!u%$!sL'!x:2!ut'D!vV<C!vV1C!vV3D!vV<!s`0T!s`0k!s`&!vV7C!vV1D!v@+C!vV-!s<1!vVUEfD!sc'!vV0C!vV%!s,$!u%$!sL'5!{h^FQ1`fCO1fB!{h%E!s6-fD!{h-F!wL<E!wL1E!wL3G!wL<F!wL1F!wL3G!wL9F!wL1G!w6+F!wL-!s<1!wLUHfG!sc'!wL0F!wL%!s,$!u%$!sL'5!zz7H!ur<G!ur1G!ur3H!ur9G!ur1H!u\+G!ur-!s<1!urUIfH!sc'!ur0G!ur%!s,$!u%$!sL'5!z>\JQ1`fGO1fF!z>%I!s6-fH!z>-J!vh<I!vh1I!vh3K!vh9J!vh1K!vR+J!vh-!s<1!vhULfK!sc'!vh0J!vh%!s,$T!s,%!sL%5!yZ0!u6$L!u69K!u61L!tx+K!u6-!s<1!u6UMfL!sc'!u60K!u6%!s,$T!s,%!sL%5!xvZNQ1`fKO1fJ!xv%M!s6-fL!xv%!v+$N!v+9M!v+1O!un+N!v+-!s<1!v+UPfO!sc'!v+0N!v+%!s,$T!s,%!sL%5!x:-!tf$P!tP+O!tf-!s<1!tfUQfP!sc'!tf0O!tf%!s,$T!s,%!sL%5!wjXRQ1`fOO1fN!wj%Q!s6-fP!wj%!u\$R!uF+Q!u\-S!s<+R!u\XTfS!sc'!u\0R!u\%!s,$T!s,%!sL%5!wB+nfT!tK+S!tKXUfT!sc'!tK0S!tK%!s,$T!s,%!sL%5!w#VVQ1`fSO1fR!w#%U!s6-fT!w#%nfV!uA+U!uAXXfWQ1UfV!uA3V!uA%!s,$T!s,%!sL%5!vd&!t3OYfXQ1UfW!t33W!t3%!s,$T!s,%!sL%5!vLTZQ1`fWO1fV!vL%Y!s6-fX!vL%!u%O[fZQ1UfY!u%%Ag00_IS1qf[O1Q1A!so%!s3&g00``S1rg00agS1s!t{CUfZO1O8f\f[O!#M5%c9S1tf[Q!#]B%p,1KO2S1u!s/$3Q19g00d=S1vQ1VQ1;!u8%f0O1g00dVS1wQ!#eb$xO3O1S1yQ!sP'f]f1O1Q!s?%!#Vc$i201xpB1120!#4?&!wX,!uH$S!s,%T!s,%Uf[!wXX^Q1`f[O1fZ!wX%]!s6-f\!#XG&f0Q1qf]!vt/^!s3$Q1rQ!vjG]!vj$_f^!{c&tf^Q!vW-Q!v'/`!v'4!u~1!tP'_!tPP^!tP$`f_!tP+_!tP<a!tP>!wN/!tP$S!s,%T!s,%Uf_!wNXbQ1`f_O1!v@%_fa!s6-f`!wN,!ur&a!urPa!ur$cfb!ur+b!ur<d!ur@!tALb!tA$dfc!tA+c!tA<e!tA<!w3/c!w3%!s,$T!s,%Ufc!w3XfQ1`fcO1!v/%_fe!s6-fd!{[/!ucId!uc$ffe!uc+f!uc<h!uc>!sa$g!sa<i!sa:!vD/g!vD%!s,$T!s,%Ufg!vDXjQ1`fgO1ff!vD%i!s6-fh!vD/tfi!u'<l!u'Fj!u'%!s,$T!s,%UfjO1O5f!sN0k!sN%!s,$T!s,%Ufk!uS%!#dU'!#Zz&l!#K&$MQ1h!#e#,2S1z!wl&!sU/S!sU'!#eP7!#K}&!sJ&X!sJ2g00e8S1{g00fFS1|Q1U!sQ$1Q!s2$!sT'1S1}!s}0\!#eh&=g00g_S1~!s`+O2O1S20g00i:S21!s>+S2!}=$!s`,Q!s[$!t1+O2S23O1S24Q!s\$!tJ,25O2S26!tO&Yg00jWS27Q!sw%YQ24Q!#6a&!#J-YoQ1`flO1fk!yF%n!s6-fm!#=s$!wi1n!vn%!wW9o!wWFo!wW9Q1{!wA%!sG$1Q!w><!v\%!sL%!w9%8!vV%!s9%S29O2Q!vS,Q27Q!s9$!vN&8!vN1!u94p!u9Fp!u9Cp!u9Hp!u9,:!u9&!s9$S2;!u95;!u9,:!x_^sQ1`fpO1fo!x_%r!s6-fq!x_5Sfr!v/Fs!v/Cs!v/Hs!v/,<!v/&!{o&=!v/5=!v/,<!x@>Tft!tkCt!tkHt!tk,>!tk&!s9$S2?!tk5?!tk,>!wr\wQ1`ftO1fs!wr%v!s6-fu!wr5Tfv!uaCw!uaHw!ua,@!ua&!s9$S2A!ua5A!ua,@!wL3!tE'x!tEHx!tE,B!tE&!s9$S2C!tE5C!tE,B!v~Z{Q1`fxO1fw!v~%z!s6-fy!v~+!u;'z!u;H{!u;,D!u;&!s9$S2E!u;5E!u;,D!z~4!t%4|!t%,F!t%&!s9$S2G!t%5G!t%,F!v<Wp+01@Q1`f|O1f{!v?%~!s6-f}!z?/!tz4~!tz'!tw&!s6&!tt31Q1U!t8$!sE&!u$%!#;o1!sF,!s&$2!sf6A!sfBA!sf,!v#WDQ1`!sm&!t\%3!s?&C!s?4p+01B!v9%!tq1C!tqBD!tq,g00k5!tsC!#}t@!vB$AQ1Yp,1K!sF$O2S2H!s7$2spg00lPS2IQ1hQ1D!$6x0!$6r'2JO1S2K!s2%LO1S2MO2S2NO2S2OO2S2P!t4+Q27p,1S!uU%1\p,1S!$6S3!$8A4E!#}>,2QO1S2R!u{$!s$32Q2NO2O2S2S!t@%g00lmS2TQ27!#y$'O2S2U!tM%!#y<,zO2S2V!sf$S2WO2S2X!u'/!#p|'O2S2Y!sd'g!sd0Z!sd&[O2S2\!sd1j!sd,]!sd'!#j^'!#FE$!#73'2S2^O2S2_!sv&`O2S2a!sv/g00mIS2!uG+!sx&!s7'Q1PO2S2c!v++d!t[1l!t[,e!t['!s:&!wS32J!v},S2f!w$&S2gO2S2h!tb2nVS2i!z9$!t'%j!tf'!s;'Q26O2S2k!sk&lO2S2m!sh/o\S2n!sh-oQ2T!sh$!s;'!#:a&}O2S2p!t]+qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2y!~s%2PQ2y!~>WI!}}&F!}}%E!~>+H!s?4p+01G!~>$!t<&AQ2SQ2x!tEWM!t+&J!t+%I!tE+L!s?4p+01K!tE%!t<%AQ2XQ2w!tEWQ!t+&N!t+%M!tE+P!s?4p+01O!tE%!t<%AQ2\Q2v!tEWU!t+&R!t+%Q!tE+T!s?4p+01S!tE%!t<%AQ2aQ2u!tEWY!t+&V!t+%U!tE+X!s?4p+01W!tE%!t<%AQ2dQ2t!tEW]!t+&Z!t+%Y!tE+\!s?4p+01[!tE%!t<%AQ2hQ2s!tEWa!t+&^!t+%]!tE+`!s?4p+01_!tE%!t<%AQ2mQ2r!tEWe!t+&b!t+%a!tE+d!s?4p+01c!tE%mQ2rg010a!#;2]AO<Q2T!s3$1KO2g0127S2z!$C7E!tp&h!tp&f!tp%eO3S2{p+01g!$CTS!#;76!#:v$|O1S2}!#6r-~!tM&i!tM530Q2{Q1R!tS%1Q1S!s0+T!s0+U!s0&O?S3!#b6$!#Bh$W!sH+!$?78!sE+!$?:5!sB+!$?=0S32!vw%R!wnX2~p,2HH!w2$!t0$!ue$!uc$p+01ag013lS33!#AG2g!#>:$S34O1S35!#;+&]Q34!s>%6Q!s[&:!v_%2S37O1S38!sQ-!s7$9O2S3:Q33Q23O1S3;!sG&24O2S3<g014QS3=Q1hQ2MO2S3>Q!#?B%hO2S3?!sU'MO2!s?&2NO2!#^X$S3@!s/'!#<w'!s\$Bg0159S3Cg015US3D!t,%f1O3pB0000i212HapB0121S3EQ3BQ3C!t9'!t-+pB1!sF$Ff1g0169S3Gg016Sg0179!t<'O2Q3?eS3HO1S3IQ3@!vg$=Q1=g017ZS3Jg018:S3Kg018fS3Lg019RS3M!sI%:;S3N!sW$iO2S3OQ!s?$Q!s:&!$A2%2S3P!s9'dO2S3QO3S3RO3S3Sg01:dS3T!y>$;PS3UQ3KO1O3S3VQ1>!s3$g01<0S3W!tA%<NS3XQ1=f!yw$Yf1Q!s5%3O2S3ZO4S3[g01<lS3\Q1=!sd$=JS3]g01=nS3^!s;'>YS3_g01?8S3`Q3`g01?XS3ag01@8S3bQ!sQ&Q3_Q!sG$Q!sB%\S3c!tX%AGS3dQ1=Q2~O2S3eg01AjS3fg01BQS3g!ug$!#E~%2S3hO4g01C4S3iO7S3jQ1wQ3`O1Q3]!t:7Q!tQ9Q!tL'CTS3k!w3$!t7%!uv$lQ3!~g$mg01D7S3n!sD'E!tU+oO4Q3iO7!tM,!t6>Q!t1&lQ3hO3S3pQ3nQ!si+S3qO8O8g01D^!sj,aO2S3rg01E@f0f2Q!z6$F2S3sg01FRS3tO2Q1VQ!s6$G2f0f!zE$tO3dg01G!~&$27f1O3O4S3ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|,$5i264__x2!s4$6i274__x3!s4$7!{Q+!}Q$~f!#G^&Zf1!x@$!$VU%Q1Zf!s2$f4!|i-!|o'5!s+$6!s+$7f0p+01m!#MP'f7p+01bO5i287__arith!tt$8i296__sat5!s6$9i2:!s6%4!s6$:!s<';5cstr1!s5$;i2<!s5$0!s5$<i2=4cstr!s4$=!tx$u!#4~%eQ35Q36Q38Q3:Q3;Q3<Q3>Q3AQ3EQ3FQ!~I1Q!}'&!|~'Q3[Q!|K&!zZZH=S3v!yO0w!yO2x!z=,xO8Q3rQ3u!xP%!xD%!x;%!x3%!x'%!w{3!$Q_$0f!{;$yf!#iP%1\f1f2!x'%S3z!wp>,2sp!#ST&:p+01lO2O1S3{!x2%+01aO!wT%8!wT%!w`/!wW%!wN%!wF%OCQ2zQ31Q32Q2z!$:s$Q2{!$JvD!#:P&!$Jy+!s8+!$BD,!sq$!$C#8!sg4!s8,O7S3|!sj1!$<S8!sj4T!sj0}!sj$k!sj'!$7G5!sU'6S3~!sS$m!sS%!sJ$!sF-4S40!sF$n!sC63S4!#?x$!$+EK2~Q!#A'%!sk+<S4!#yA-!s=&!#ABA5S43O2S44O2S45O2S46O2S47O2S48O2g01H`S49!#@U^Q1dQ1ig01J7S4:g01JbS4;!s<%O2Q3?g01K:S4<g01K_S4!{K$4;Q1]Q2Tg01L>S4>Q1dQ27Q3GQ1=Q2!tm$?!x6$h!s:&1hO2S4@O<!~`H!~W2g01L`S4A!~7&!~a'!#8n?d!tX,BQ3f!s7&!tU%C!#9a&!~=:Q3?f0!|qN4Q4:!v1$i!$YQ&!s%2iO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4J!#Bi$!#]U+4O1S4KO1S4LO2S4MQ4<Q!wC1Q4>!w&&4@Q4JQ4L!w3&!sX%N!w3YQ!w-P4C!v{,!tE%O!v{C4M!v{QO@g01M>S4Pg01NES4Qg01Na!x=$=O2S4RQ1dg01OA!#;#$1S!{J'!{j-O6S4Sg01PTS4T!sa%Q27Q27O4S4UO4S4VQ4QQ4RQ1iQ4SQ4UO4!|n$Q4S4WQ1Cp!#LI$!#64Fh!#643!s8$p!#JI/VQ!#J?4h!#J?%4XO1S4Y!#Il+!s7%ZO2S4[!#JB/gO2S4\O1S4]!sT-\!sl%^!xay!|X&D!#C@&4_Q3nQ4_!xfC1Y!vT,!sc'!xxCS4`!x{/S4aQ4YQ4[Q4]Q!uV=p-0Q!#>}6XQ1=f!u%$b!#?/Ag01RCS4c!#?KSQ!#3t%l!v+&g01RgS4d!sX7f3O6S4e!#FqJ4BQ3n!t$,S4f!#@/Bi2>4__p!#EJ$>!v4&1A!#OY$f0O2!#E2&27!v5%g!#?~3>f0Q2W!{^+fNO3!wxA!wu/!wrC=!#5E&7O1S4hO2S4iQ!#QT'4h!#QT+IQ1h!s7$S4j!#Q_'4k!s/'l!#Pz%!#QJ$4h!#QJ+!#QD%4m!#QD/!sk,!#QD%4nQ3IQ4kf4Q3HO1S4o!y],!s%%!#O]+Q3W!s7$!s+%Zf2!|M'O4f!|Y+O4S4p!#F+B!yv:!yD:5O6S4q!}RB!#F\%g01SKS4rQ!#7I%!#N'$4O2S4sO3S4tO3Q3ng01SnS4u!sL&11Q2L!#@}$v!y{&O7S4w!#Ow^Q3hg01TQS4xQ4t!#OIP!#Hx&!u=&_Q3hO3O3S4yQ3nQ!u,,8O3S4z!{}+{O8!#I0N!|'1!s%%Af3!#I>&!#o\$f!#zj$!#nf%4|!#\P$f!$7A%f3O2S4}O!s['!s=%!#5:$f!$tw$!z00!#Iq7!|},U!#^%+!#9N-2!#x<%!}A'QfrO6!}C%i2?!#Ne$7!s6$?!}S5i2@!sH%!sX%@!sN-!}iPI!{~4JQ3KQ3L!#YX/4DO2S4~Q3SO3Q3TO2Q!#Y6+50!|W9!s+%Yf3!|]-!s2/!sU8Z!sU;S51!s5/O4!#PH^Q3eQ3f!#WY,5O1O2S52!{64!~FP!tA@52Q!#Xt+5O2S53!t<'4q!tAE!#Y3E53Q3e!~f$!#9K+!s}+4fO8!|VWS54!y50!#Wi$2O2S5!$@n$Yf3!s5%6f4!#Wn'3!#]A$57!#S5&27!|b$58!|B2!|H>S59f0Q2O!#X4'p+01nf8fVp+01cO!|%%!#:VGS5:!{nB4iQ4lQ4mQ!#9/&Q!#9$FYf1Q51!zJE!#8f:!#8KB!yC$4KO2S5;Q3nQ!#7m,!yFawQ3nQ5;!#7eP!s[$!#7>'!ycY<!#7>6f!#7/&Q3z!#6p&f3!#6cMS5=f0Q2H!#Yb320O2O1p+021fYp+01e!#6`&!s+$?!yS:!#6L;S5>!y_B!uR,!s%-!#6R8GO2S5?!s:1FO2S5@!s:1EO2S5A!s:'OQ3PO3S5BO3O3S5CO3S5D!#7:%!t51!t&+4~Q3QO3S5E!#7d5FO3!#7f8XQ1=f4O2S5Gf2!sA67O2S5Hf7!#7J-If5!#7J-!#82'!s:&f3!sh06O2S5J!sh/O4S5KO4S5L!#IFDU8S5M!{bV!#?l$!#iH,2RO2S5N!#7B&2Q4K!#8]$OO3S5PQ5O!#6S1S5Q!#@xP!#C7'!xM$RO3S5SO3S5T!}=$P!#Bz+5U!~6aeQ3fQ5!#T`&S5V!#CqaQ4xQ5S!#;\I!v1GoQ4sO3S5W!up$N!tw+X!#;FfN!#;F+!#g#'5Y!t$+!yDW!#Eq$!#o2+!#=y@W!y=2Z!#5}$S5[!#<kRi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%Ci2D4__x!#6`$DQ!#4-6g01U\S5\!#6Z$Q1Zf5!}2%]f6O2f0!#iH'!#GC&4O2O2Q5]O2O2S5^!#>3%!~O$_!#GP%3!sQ&!sn$`!#GP'!t#&af8O2S5b!#>M%9!#>M%c!sD%dQ!tZ'f5!#H$-6O2O2!%A@,7f8O2f5O2S5e!#8W3!#?+HA!s+$B!s+$C!s+$Df0!#?8'!#Hf,!#kU%!#[>/n!#Hn06f7fnp+01ap+01bO<!#9@,!#^,<@i2E1A!s3$EQ2zQ3|Q48Q!#fad4D!#c'&dQ4D!#S`'!#bK%!$?Y$5fO2S5g!#bH9dQ27Q4?Q4DQ5f!#bH%!sX%h!#bH~!#bH'!#fE,!tE%i!|t+!#\`95g!#fEW4DQ!#ee&5f!#c\$5j!v39!v&%5h!#eU%!#eJ~!#eJ+5iQ3fQ!#e?D5j!#e?RQ4PQ!#d7'4D!#d7+Q!#d2-!#rM<h!#rM3!#d$5R!#PrF!#hddnQ!#lVD1Y!u;$h!#bgD!vH/S5k!#bd]!#bZC!#Iu;fQ!#ac/!#a6D!#Gl&l!#a1+!#Mr$!#a1&!#a#6S5mf0Q2[!xV+fJ!#a&m!#MOG!#F}1!$14%g01V6S5n!s1&_!sT$hO2S5oQ3PO3Q3QO3!#F05p!wA,!#_xDw!#A8e4s!#M?P!#D+4!#]~$5q!#MX/S5r!#]pc!#]P+f3!#]E,4}!#MTOsf0Q2Y!#]<4S!#]<,!yS'Mfn!#MZ`Q5:Q!#M]g!#LN'!#MG'!yb$Q5oQ5AO3Q!#M9$!yW'5FO3S5t!yR+!#K%CQ!#H[D!#H-hR!x~+u!t?D!#GNC!#Fna!za%!#Fn+!#FA+v!#\-WA!#F1$!#F%$!#Ey=Q5^Q!#E2+f6O3Q5bQ!#DX05`!#DL%!#D<nS5w!#D?GS!#D?,g!#D?,j!#D?T!s-$!#D:$}Q47!#D:fE!#D:,E!#D:+OO2S5x!#D,BEQ1O!$'\&!sX$y!#D,~!#D,6!tE%z!#A6Cx!#D,XE!#D,'1O!#D,%{!#D,9!v&$5y!#D,~!#D,4z!#D,I{!#D,`E!#D,9!$6h<h!$6h3!#D,5NQ!#AuHQ5lQ!#?q$`!tB+fF!#?q~!#?q5!#>{,!#]h-!#]6&2Q3Z!#xD0!#fYy!#[A$!#fNM!#8j,!#>uXQ!#=|$]!$Rv+!xY/!#=|&!w^'Ifj!#=|~!#=|>!#=:,!#s#5XQ1=!#Ui$|f4!#bY-}!#c''5I!#b10f1Q5K!x8E!#;u9!#`zT5!#?\%!#`i/!#?1~!#?1+3!#F#2!#=Mm!#;o1X!#;o9T!#;o,j!#;o,f!#;o_~Q46!#;ofG!#;o,G!#Y'/FO1S5~O2S60!#;wBGQ5~!#X~&!sX$1!#X~~!#X~7!tE$2!#9$B60!#;wXG!#X~+~!#;w$63!#;w9!v&$61!#;w~!#;w362!#;wH63!#;w`G!$>7/WH!#;y+!$Jw9h!$ci$!#;b+J!$KS$!s\DO6e!#<1Pg!st+f>!#<1O2ee!#<5_!#XLle!#6VI!$I0%fO2O3S64!#;~;!yH@4!#zZ1!#Y^F!#Y['f1!#j>'2fO2S65!#zN&!$Tw%!s=$!$9;2!$;v,e!wt,A!wt0!#<ET1!${</g01XYS66O2S6!$:d$eQ5:!#[[$!zH$!s7$>!s\%!s7$Q39O2S68!sS&!#=6O!#T-'5C!#yg8@Q!#yY5O3S69!#BTB!#=O$}!#y54Z!#=O[!ytG!#xT-|O2S6:Q5OO3S6;!#xD4!yxG6;!#>/~!#>//!u7%hQ3oO3S6<!tL$:!#>=2!t$X!v3$6:!#vK+h!#?<3!w8V!v?%!sr,!sSA<!wA0!#W&$!#@V\Q!#E92!#ua,3f4O2S6=f4!#ua+65Q6=!$=w$TQ2~f5!~I+!sT&>!s9+Zf6!$e[$4O2!#WS+4!~p$!sK'5a!#vP$!#WTX!#BT-!#BJ'l!#B8+!#B6,9!#3a,!#8Q<!tt%6!#3#&!s3$8!%0',O2eO>!sR$EQ2zQ40Q45!#BZfI!#BZ,I!#BZ/5O1S6?O2S6@!#BZBIQ6?!#BZ%!sX%A!#BZ~!#BZ6!tE%B!#?cC@!#BZXI!#BZ'6?!#BZ%C!#BZ9!v&$6A!#BZ~!#BZ4B!#BZIC!#BZ`I!#BZ/YaQ1{Q1}!s+$aQ1C!%#B%j!%#B%!#BW&O3!%60-!$Z16f0O2S6D!#W{$!s3%EO7i2F1!$zG$Fg01Z?!%FR'!#B~&1S6F!tK+!tH%!t7=6DQ6EO!#40$Fp+01FQ1}f\O6!se,i!se>2p!#Yi&}O2S6GO7!#ZM+j!s^A6Gp!%#k'f0!$\@5i!$\@%6HO1S6IQ!$[j'6H!s>%J!$\=/hO2S6KO1S6L!sQ-!$55$6MQ!$Z'0Q6IQ6JQ6LQ6M!#F@Dq!u@,f:!#FAO!t5A!#[LC!$[L3!$Bj+!#VM+6N!#FUZ!$TZ84O6!#<dAw!|f$!#FW54{!#;=M!#r|-Af2Q2TQ3y!#F+2!$0A,2!$QC4!#:%0>f0Q2oQ2p!wu-=!$sv/!#FBT!y>H4Q!$I66of9fWp+01d!$I6N!yIYQ5<Q!$DG;1!$DG&2fZp+01f!#^ma!tpA!#@N11=Q!#Gy95G!$\m1!$Av9!sS%J!#H>-f6!#HJ-!#HE~!#HE$!$Ah+E!$Ah&6OO3S6PQ6!#HJP!$Jx$6!#_SL!stAeQ3fQ6O!#Fs3[!#_/bQ!x55!#E`-4f5O2S6Q!s,%R!#Ec&3yQ6Q!#Ec,6!~$+!sW$!s6+Zf7!#E`$5!#E`0!~L-5O2!sW-\f6f7O2S6S!#Eu^!s+$C!#aQ/!%$:,mO2O1S6!#aK$!#3L07f8p+01bp+01cO:!|L-!#aI=i2G2Zi!s4$GQ6F!#<C$m!#>O+!%>k&g!#>O$fO3S6U!t@$!#=c,4e!sg$!#F\$1Q44!#F\fH!#F\,H!#F\-2JO1S6VO2S6W!#F\BHQ6V!#F\&!sX$X!#F\~!#F\7!tE$Y!#CeCW!#F\XH!#F\+V!#F\%Z!#F\9!v&$6X!#F\~!#F\4Y!#F\IZ!#F\`H!#w18!%V-+!#Cb24Z!v>$Q!$5B$Z[!&0O$1[;!#C^-Q27O4i2H1ipB012Hp!#bj/BQ!$v'H!#C%+l!t_,!#C%Q!#wOd!#5u%!$gB?!#;8&!#:c,S6[!#:r/!#;S6!sd0|!sd1\!sd05!#<,15Q3Z!#;cH!#DLP7O6S6]!#d>J!s/%!#<%$6O2Q52O3S6^O3S6_Q!$`tm!$yV%!#^\$KO2S6`!t#&S6a!#]Sh6`O3Q4xQ6^!t$+b!#Fw/!#<aa>!yj61Af5!#;F%0Q6>!$q|'Q58!%ON%6>Q5a!$;T'3!#<0-4!$qs:!#;nH>f0Q2jQ25Q!&$Z'!#|j%1Q!%ig3!s>%!%m9$!}>+=f^f!#[/0!#}1~!#}11!s%%!$bl8HO2S6cQ5D!#g#'!sM16c!#gC8!~?EHf9!}J-4!~<0!sU0XQ1=f9O2!sV0!s2-!$s;:!s^$8!s^=!#G]'5|f9Q5J!#GF_!$#6B!}z%!#~xo!}dE!}+-!$\Z&!#~rfi2I4__x8!s4$Ii2J4__x9!s4$JQ!yx>!#G<08O2S6d!wg$!$\Y-6SO2Q6d!#G@,!&-C&7!$[J$!%vw%!sh%Q1\f9f:O2!~6%6S!s;%YQ5c!$>R$!#GW&6!~M/7O2O2!sP'1\f8!yu$6!#GTA!#G`O!s+$D!s+$I!s+$J!#Gr$!#3'11nO1O1!#g+1!%uy3n!#3856f7fZf^p!#gM+?!#3D,!#H:=Q1nQ!#Gc43!#Gc-2Q43Q2zQ1qQ2{O!&G/+!s4$S6eQ1!&ARE2!%]f-8!%Ff$O3S6f!sd$tQ2{!&<6'S6g!&<91!#a?9f1O4!&<N5S6hO2S6iO2S6jO2g01\Ug01]g!sb$Q2{fyg01_!#^:$!s'+!%_q$g01`E!t2&!tS$AQ1Y!t;$g01aNS6kQ18!#b0$l!#Fa%lQ68!yX$of1!#XDG!#6h@!$Kn'4~Q3R!$R:,!sM2!$rJ-!$Ra6O3S6m!#w8A6[!#V=76\!#A4]!#5N@:Q!$jHL3oQ3f!#?,%6:Q5NO3S6n!#A,L!%]&_Q6nQ!%%Z7!#AAWm!#w`8!va;q!v7M3p!$V7$!v4'S6o!#vEp1AQ56Q2Tf2Q6>O2O2S6pQ55Q!#uI$!s6$q!s3$7f6O2S6r!$\_%6Qf6!|0$f6Q6R!s_%s!#6BXf0!#Vm/n!#_|%1oQ!}E%8O2!#W?'f7f9p+01cp+01d!#Az/!#O#B2i2K2Hx!u}$K!s+$0!#QCG!#cL9mf7fUp+01b!%,\O6t!tCB!#cOU1o!#cO&0fX!v7%!%$p`6uO8O5Q2zQ6eQ6jg01b8!#8c%3JQ4RQ!%ME&p+01f!tY0e!#[s$vO4Q3UQ4RO1S6wO3S6xp!#7E%p+01Yfug01cRQ!s=&p!#7M3d`!sB'O2Q6tQ6ug01el!t?%6vQ6w!s1+!%auI!$4d>!}E@l!#cM1!},?!v5$Yf0f0O2!{\%!%e>%O1!wX-!#T%B!%d?L!uK3!#oZ-!#eED3w!uKH!#3R$!#37&YQ3yQ3y!uV'!~4%f0!#@`&O2!u_MO7O9!#X\$g:S6y!ys6gQ39O4Q6wO3f0O2g01hB!}=%!#`s+!%U-3p,2HL!#=DB!#Pd5!#<?C!#VH2!#<8$f!sU95!#<n$!%?WO!#K69!#<zV!#UJ%}O2S6z!#=,Zz!%/7+2RO1!$<m${!#:+'g01i[!sr7O5!#=W~!#=W${!#=Wsz!sr3!wU:6oQ6]!$4>b!s+$!#X&65\Q6pg01j?S6|O2Q55Q6qQ6r!s?$sf9!#lS_>f0Q5!&=5$Yp,1Sf7!#=[$7!&?v%g01j\S6}O!#yK$!sQ'!%%7+!sV+2V!sH2g!sH4Z!sH2j!sH4_!sH12!t45c!sj2l!sH367!sj2!#MK'!sk,k!sI$6|O2!s$/Q!#o9%f7!#?E+6!#o7TQ!#4g3!#LY&4!#5#2,1SQ6}!s>4!&Bh/!sC5g!sC?!$`G&2^!sC5!&AI-!s`5!&A'&66!s`6!&@C-!#6}$!s$1f1O2eQ6yg01k`p!%e9>!sP$O:!#BU-O8Q2zQ6fQ6iQ19Q1vQ6y!#PnJhO1O8Q6lO2O1g01llp!#j?&jp+01k!#PR+f1fsf1f0O2O6!#C{/6fe!tN$gQ6hg01nP!sW$!w{&!&3o1fmO6!#Qd$g01o[!t;,!t60n!t6&5!u\04!#\R%42efk!s4'!#\f&!&25$!#NH$!&9AO30!#Az%gO<ei2L3HFK!zG$Li2M3HIN!tL$Mi2N4HOUT!s4$N!tn%n20010!s#$12!s/&i2O1H!sK$Oi2P5Hstrm!s5$P!sZ+1!sZ3!sU'Q3HP!#4v$Q!sSER3HHD!s3$R!sSES3HPV!s3$S!sSET2HW!s2$T!sREU2HS!s2$U!sREV3Hsp!s3$V!sS?2!sS$W3Hol!sS$Wi2X3Hao!s3$X!w@=!t5'Y4Eout!s4$Y!sTEZ3Ein!s3$Z!u8E[2Lh!s2$[!sRE\2L!uc%\!sRE]2Lw!s2$]!v7E^2H!#b$$^i2_3HGR!s3$_i2`2MF!s2$`!t?Ea3HAG!s3$a!sSEb3HR!z$%b!sSEc3HR!tn%c!sSC!wcEd2Z!xe%d!sRC!s+$G!sxEe2Zs!s2$e!sREf2C!x\%f!umEg2C!x\%g!sREh2C!x\%h!x\Ei3HRL!s3$ii2j3Ha!%m~$ji2k3Ha!sy%ki2l3HS!&4H$li2m2H!y'%m!uZEn2H!#3x$!#6q%n21!sR<o2b!vZ%!wZ%Fi2p1X!s1$pi2q1!#5=$qi2r2m!tt%ro").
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



(** * The callee's kit at the call: DKHA at SP with frame 0 and window Kc, DKF at Kc *)
Lemma dkha_callA : forall m1 m X (ra' : word) (Kc : Z),
  DI m1 m X -> AF m -> ret_ok ra' -> 0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 336 ->
  DKHA ROM m S p zp X flush ra' SP Kc 0 /\ DKF RNG Kc S SP p zp X.
Proof.
  intros m1 m X ra' Kc HDI HAF Hret HK0 HK16 HKc.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA) as (Hs16 & HKK16 & _).
  unfold DEFL_FR6a in HFK. unfold HIGHMEM_LO in HHI.
  assert (HWX : DWF X).
  { constructor.
    - rewrite Ews. exact Lw.
    - rewrite Ews. exact Lp.
    - rewrite Ehs. exact Lh.
    - rewrite Elbs. exact Epbl.
    - rewrite Elbs. exact (wf_lbs _ HWF).
    - rewrite Ews. exact (DeflSlow6_1_free.wf_wsz _ HWF).
    - rewrite Ehs. exact (DeflSlow6_1_free.wf_hsz _ HWF).
    - pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Hao0. lia. }
  split.
  - constructor.
    + constructor.
      * constructor.
        -- lia.
        -- unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
           pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HRG0. unfold zr_regions in HRG0.
           apply Forall_cons_iff in HRG0 as [_ HRG0]. constructor; [cbn [fst snd]; lia | exact HRG0].
        -- rewrite Ein. exact (zrh_in _ _ _ _ _ _ _ HL).
        -- exact (zrh_W _ _ _ _ _ _ _ HL).
        -- exact (zrh_HD _ _ _ _ _ _ _ HL).
        -- exact (zrh_PV _ _ _ _ _ _ _ HL).
        -- unfold ZRF. rewrite Ews, Ehs, Elbs, Eout.
           pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM0. unfold ZRF in HM0. apply Forall_cons_iff in HM0 as [_ HM0].
           constructor; [cbn [fst snd]; intros x Hx; apply MF; lia|].
           eapply Forall_impl; [| exact HM0]. intros [b k] Hb x Hx. apply HGR. exact (Hb x Hx).
        -- unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
           pose proof (zrh_apart _ _ _ _ _ _ _ HL) as HA0. unfold zr_regions in HA0.
           apply (Defl6_5_free.apart_all_shrink0 (sp - K) K); [exact HA0 | lia | lia | lia].
        -- exact HRC.
        -- intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
           unfold ZRF in *. rewrite Ews, Ehs, Elbs, Eout in Hx. cbn [in_franges] in Hx |- *. lia.
        -- exact (zrh_O _ _ _ _ _ _ _ HL).
        -- exact (zrh_S8 _ _ _ _ _ _ _ HL).
        -- exact (zrh_S1 _ _ _ _ _ _ _ HL).
        -- exact (zrh_strm1 _ _ _ _ _ _ _ HL).
        -- exact (zrh_strm8 _ _ _ _ _ _ _ HL).
        -- exact (zrh_HD2 _ _ _ _ _ _ _ HL).
        -- exact (zrh_PV2 _ _ _ _ _ _ _ HL).
        -- exact (zrh_PB1 _ _ _ _ _ _ _ HL).
        -- rewrite Ein; exact (zrh_I _ _ _ _ _ _ _ HL).
        -- unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
           pose proof (zrh_band _ _ _ _ _ _ _ HL) as HB0. unfold zr_regions in HB0.
           apply Forall_cons_iff in HB0 as [HB1 HB0]. cbn [fst snd] in HB1.
           constructor; [cbn [fst snd]; unfold amem_rng in *; lia | exact HB0].
      * exact Hret.
      * unfold ZR6a, ds6a_windowA, ds6a_prevA, ds6a_headA, ds6a_pendA. rewrite Epbl.
        repeat (split; [assumption|]). exact Zo.
      * exact Hfl.
      * exact HWX.
      * exact HRD.
      * exact (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH).
      * lia.
    + pose proof HAF as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15).
      unfold AF6a. rewrite Ews, Ehs, Elbs, Eout, Ein.
      do 8 (split; [assumption|]). split.
      * unfold StackA.stk_shz0, DEFL_FR6a in *. eapply DeflKitA6a.shz0_sub; [exact A9 | lia | lia | lia | lia].
      * repeat (split; [assumption|]). assumption.
    + split; [clear - Hs16; Z.div_mod_to_equations; lia|]. split; [exact HK16 | reflexivity].
    + exact HK0.
    + unfold HIGHMEM_LO. lia.
  - pose proof (dkf_open _ _ _ _ _ _ _ HF)
      as (FI & FK & FS & FW & FPV & FHD & FP & FZ & FO & FSw & FWw & FPVw & FHDw & FPw & FZw & FOw & FIN & FINw).
    pose proof (dkf_imgsh _ _ _ _ _ _ _ HF) as FIS.
    unfold DKF, ZRF. rewrite Ews, Ehs, Elbs, Eout, Ein.
    split; [exact FI|]. split.
    { apply Forall_cons; [cbn [fst snd]; eapply rng_sub; [exact FK | lia | lia]|].
      repeat (apply Forall_cons; [cbn [fst snd]; assumption|]). apply Forall_nil. }
    split; [cbn [tl]; repeat (apply Forall_cons; [cbn [fst snd]; assumption|]); apply Forall_nil|].
    split; [exact FIN|]. split; [exact FINw | exact FIS].
Qed.


(** * Memory merged on a range list *)
Fixpoint in_frbA (F : franges) (x : Z) : bool :=
  match F with [] => false | (lo, n) :: F' => ((lo <=? x) && (x <? lo + n)) || in_frbA F' x end.

Lemma in_frbA_iff : forall F x, in_frbA F x = true <-> in_franges F x.
Proof.
  induction F as [|[lo n] F IH]; intros x; cbn [in_frbA in_franges].
  - split; [discriminate | intros []].
  - rewrite Bool.orb_true_iff, Bool.andb_true_iff, Z.leb_le, Z.ltb_lt, IH. tauto.
Qed.

(* b on F, a elsewhere *)
Definition mfrA (F : franges) (a b : word -> option byte) : word -> option byte :=
  fun x => if in_frbA F (bv_unsigned x) then b x else a x.

Lemma mfrA_out : forall F a b x, ~ in_franges F (bv_unsigned x) -> mfrA F a b x = a x.
Proof.
  intros F a b x H. unfold mfrA. destruct (in_frbA F (bv_unsigned x)) eqn:E; [| reflexivity].
  exfalso. apply H. apply in_frbA_iff. exact E.
Qed.

Lemma mfrA_in : forall F a b x, in_franges F (bv_unsigned x) -> mfrA F a b x = b x.
Proof. intros F a b x H. unfold mfrA. apply in_frbA_iff in H. rewrite H. reflexivity. Qed.

Lemma mfrA_agree : forall F a b, agree_out F a (mfrA F a b).
Proof. intros F a b x H. exact (mfrA_out F a b x H). Qed.

(* F4 (unit-d): the fake region (fake_out) without the z_stream's bytes, clamped so that it is right whether the
   z_stream sits inside the fake area or apart from it (a negative length is an empty range) *)
Definition FSA (L : ABase.alayout) : franges :=
  [(ABase.al_fake L, Z.min strm (ABase.al_fake L + AFake_iface.FAKESZ) - ABase.al_fake L);
   (Z.max (strm + zsl_SIZE) (ABase.al_fake L),
    ABase.al_fake L + AFake_iface.FAKESZ - Z.max (strm + zsl_SIZE) (ABase.al_fake L));
   (shadow_of (ABase.al_fake L), AFake_iface.FAKESZ / 8)].

Lemma FSA_sub : forall L x, in_franges (FSA L) x -> in_franges (FrameA.fake_out L) x.
Proof. intros L x H. unfold FSA, FrameA.fake_out in *. cbn [in_franges] in *. lia. Qed.

Lemma FSA_fake : forall L x, in_franges (FrameA.fake_out L) x -> ~ (strm <= x < strm + zsl_SIZE) -> in_franges (FSA L) x.
Proof. intros L x H N. unfold FSA, FrameA.fake_out in *. cbn [in_franges] in *. lia. Qed.

Lemma FSA_strm : forall L x, strm <= x < strm + zsl_SIZE -> amem_rng strm zsl_SIZE -> amem_rng (ABase.al_fake L) AFake_iface.FAKESZ ->
  ~ in_franges (FSA L) x.
Proof.
  intros L x H A1 A2 Hin. unfold FSA in Hin. cbn [in_franges] in Hin.
  destruct Hin as [Hin|[Hin|[Hin|[]]]]; try lia.
  (* x is application memory, the range is the fake area's shadow *)
  clear - Hin H A1 A2. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AFake_iface.FAKESZ, zsl_SIZE in *.
  rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia.
Qed.

(* F4 (unit-d): b on the fake region but a on the z_stream (which may sit in a live fake frame), a elsewhere *)
Definition mfrS (L : ABase.alayout) (a b : word -> option byte) : word -> option byte :=
  mfrA [(strm, zsl_SIZE)] (mfrA (FrameA.fake_out L) a b) a.

Lemma mfrS_strm : forall L a b x, strm <= bv_unsigned x < strm + zsl_SIZE -> mfrS L a b x = a x.
Proof. intros L a b x H. unfold mfrS. apply mfrA_in. cbn [in_franges]. lia. Qed.

Lemma mfrS_out : forall L a b x, ~ (strm <= bv_unsigned x < strm + zsl_SIZE) ->
  mfrS L a b x = mfrA (FrameA.fake_out L) a b x.
Proof. intros L a b x H. unfold mfrS. apply mfrA_out. cbn [in_franges]. lia. Qed.

Lemma mfrS_agree : forall L a b, agree_out (FrameA.fake_out L) a (mfrS L a b).
Proof.
  intros L a b x H. destruct (Z_lt_le_dec (bv_unsigned x) strm) as [Lt|Ge].
  - rewrite mfrS_out by lia. exact (mfrA_out _ a b x H).
  - destruct (Z_lt_le_dec (bv_unsigned x) (strm + zsl_SIZE)) as [Lt2|Ge2].
    + exact (mfrS_strm L a b x (conj Ge Lt2)).
    + rewrite mfrS_out by lia. exact (mfrA_out _ a b x H).
Qed.

Lemma in_franges_appD : forall (F G : franges) x, in_franges (F ++ G) x <-> in_franges F x \/ in_franges G x.
Proof. induction F as [|[lo n] F IH]; intros G x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto. Qed.

(** * The fake frame apart from the kit: in LowMem / HighMem, 8-aligned, above the image, apart from every region *)
Definition FAKEA (L : ABase.alayout) (LB : list ABase.ablock) : Prop :=
  amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0 /\ IMG6A_HI <= ABase.al_fake L
  /\ Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
            (DeflBlkApiF6a.zr_regions_ns K S sp p zp ds)
  (* F4 (unit-d, DeflApiF6a r5 narrow): the z_stream's row apart, or inside a live fake frame of LB *)
  /\ DeflBlkApiF6a.fake_okA L LB (p_strm p, zsl_SIZE).

(* a range apart from the fake frame, in LowMem / HighMem, is apart from fake_out *)
Lemma fake_disj_regA : forall L LB a n, FAKEA L LB -> amem_rng a n ->
  (a + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= a) ->
  disj_franges (FrameA.fake_out L) a n.
Proof.
  intros L LB a n (FA & F8 & FI & _) Ha Hap y Hy Hin. unfold FrameA.fake_out in Hin. cbn [in_franges] in Hin.
  unfold shadow_of in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
  unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  clear - Hy Hin FA F8 Ha Hap. Z.div_mod_to_equations. lia.
Qed.

(* ... and its shadow too *)
Lemma fake_disj_shA : forall L LB P len, FAKEA L LB -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros L LB P len (FA & F8 & FI & _) HP Hl HT Hap y Hy Hin.
  assert (NE : Z.of_nat (nshz P len) = Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  rewrite NE in Hy. unfold FrameA.fake_out in Hin. cbn [in_franges] in Hin. unfold shadow_of in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  clear - Hy Hin FA F8 HP Hl HT Hap. Z.div_mod_to_equations. lia.
Qed.

(* rwin across a growth of the mapped bytes *)
Lemma rwin_growA : forall (m m' : word -> option byte) R n,
  rwin m R n -> (forall x, m x <> None -> m' x <> None) -> rwin m' R n.
Proof.
  intros m m' R n (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) G.
  split; [exact Ha|]. exists RLO, RHI. do 5 (split; [assumption|]).
  unfold ShadowWrA.shw, Mem.wr_at in *. destruct H5 as (Wh0 & Wh1 & Wh). split; [exact Wh0|]. split; [exact Wh1|].
  intros i Hi. exact (ShadowKitA.wmono_grow s6a_segs m m' G _ (Wh i Hi)).
Qed.

Lemma disj_subA : forall F a n a' n', disj_franges F a n -> a <= a' -> a' + n' <= a + n -> disj_franges F a' n'.
Proof. intros F a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

(** * The nine regions apart from fake_out, with their shadow *)
Lemma fake_regsA : forall L LB, FAKEA L LB ->
  disj_franges (FrameA.fake_out L) (sp - K) K /\ disj_franges (FrameA.fake_out L) S ds6_SIZE
  /\ disj_franges (FrameA.fake_out L) W (2 * ws) /\ disj_franges (FrameA.fake_out L) PV (2 * ws)
  /\ disj_franges (FrameA.fake_out L) HD (2 * hs) /\ disj_franges (FrameA.fake_out L) PB PBL
  /\ disj_franges (FrameA.fake_out L) OUTB (OLEN0 + AV0)
  /\ disj_franges (FrameA.fake_out L) INP (arr_len (cs_input (ds_strm ds))).
Proof.
  intros L LB HFK. pose proof HFK as (_ & _ & _ & FR9 & _).
  pose proof (zrh_band _ _ _ _ _ _ _ HL) as B. unfold zr_regions in B. unfold DeflBlkApiF6a.zr_regions_ns in FR9.
  repeat match type of B with Forall _ (_ :: _) => apply Forall_cons_iff in B; destruct B as [? B] end.
  repeat match type of FR9 with Forall _ (_ :: _) => apply Forall_cons_iff in FR9; destruct FR9 as [? FR9] end.
  cbn [fst snd] in *.
  repeat split; apply (fake_disj_regA L LB); assumption.
Qed.

(* the nine apartness facts, named *)
Lemma fake_apartA : forall L LB, FAKEA L LB ->
  let a := ABase.al_fake L in let e := ABase.al_fake L + AFake_iface.FAKESZ in
  (sp - K + K <= a \/ e <= sp - K) /\ (S + ds6_SIZE <= a \/ e <= S) /\ (W + 2 * ws <= a \/ e <= W)
  /\ (PV + 2 * ws <= a \/ e <= PV) /\ (HD + 2 * hs <= a \/ e <= HD) /\ (PB + PBL <= a \/ e <= PB)
  /\ (OUTB + (OLEN0 + AV0) <= a \/ e <= OUTB)
  /\ (INP + arr_len (cs_input (ds_strm ds)) <= a \/ e <= INP).
Proof.
  intros L LB HFK a e. pose proof HFK as (_ & _ & _ & FR9 & _). unfold DeflBlkApiF6a.zr_regions_ns in FR9.
  repeat match type of FR9 with Forall _ (_ :: _) => apply Forall_cons_iff in FR9; destruct FR9 as [? FR9] end.
  cbn [fst snd] in *. subst a e. repeat split; assumption.
Qed.

(* a sub-range of a LowMem / HighMem range *)
Lemma amem_subD : forall a n a' n', amem_rng a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> amem_rng a' n'.
Proof. unfold amem_rng. intros. lia. Qed.

(* fake_disj_shA from the range's band *)
Lemma fk_shD : forall L LB P len, FAKEA L LB -> amem_rng P len -> 0 < len ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros L LB P len HFK Ha Hl Hap.
  eapply fake_disj_shA; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia | exact Hl | unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia | exact Hap].
Qed.

(* the image is apart from fake_out *)
Lemma fake_noimgA : forall L LB x, FAKEA L LB -> in_franges (FrameA.fake_out L) x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof.
  intros L LB x (FA & F8 & FI & _) Hx Hi. unfold FrameA.fake_out in Hx. cbn [in_franges] in Hx.
  unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, AFake_iface.FAKESZ in *.
  clear - Hx Hi FI FA. Z.div_mod_to_equations. lia.
Qed.

(** * AF at the new anchor *)
Lemma af_fakeA : forall L LB (m m0 : word -> option byte), FAKEA L LB -> agree_out (FrameA.fake_out L) m m0 ->
  (forall x, m x <> None -> m0 x <> None) ->
  (* F4: the z_stream's shadow kept (it may sit in a live fake frame, inside fake_out) *)
  (shz0 s6a_segs m strm zsl_SIZE -> shz0 s6a_segs m0 strm zsl_SIZE) ->
  AF m -> AF m0.
Proof.
  intros L LB m m0 HFK Hag G SSH (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (fake_apartA L LB HFK) as (F0 & F1 & F2 & F3 & F4 & F5 & F7 & F8). cbv zeta in F0, F1, F2, F3, F4, F5, F7, F8.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK'. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof (DeflSlow6_1_free.wf_lbs _ HWF) as Wlbs.
  unfold AF6a. split; [exact (rt_cellsA_agree _ m m0 RTC Hag (fun x Hx => fake_noimgA L LB x HFK Hx))|].
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]]].
  - eapply shz0_agree; [exact Hag | | exact H1]. eapply fk_shD; [exact HFK | exact A1 | clear - HFK; unfold ds6_SIZE; lia | exact F1].
  - eapply shz0_agree; [exact Hag | | exact H2]. eapply fk_shD; [exact HFK | exact A2 | clear - Wws; lia | exact F2].
  - eapply shz0_agree; [exact Hag | | exact H3]. eapply fk_shD; [exact HFK | exact A3 | clear - Wws; lia | exact F3].
  - eapply shz0_agree; [exact Hag | | exact H4]. eapply fk_shD; [exact HFK | exact A4 | clear - Whs; lia | exact F4].
  - eapply shz0_agree; [exact Hag | | exact H5]. eapply fk_shD; [exact HFK | exact A5 | clear - Wlbs; lia | exact F5].
  - exact (SSH H6).
  - intros P' len' HP1 HP2 Hpos.
    eapply shz_agree; [ | exact Hpos | exact Hag | | exact (H7 P' len' HP1 HP2 Hpos)];
      [clear - A7 HP1; unfold amem_rng, SHB, HIGHMEM_LO in A7; lia |].
    eapply fk_shD; [exact HFK | eapply amem_subD; [exact A7 | exact HP1 | exact HP2 | clear - Hpos; lia] | exact Hpos
                  | clear - F7 HP1 HP2 Hpos; lia].
  - eapply stk_shz0_agree; [exact Hag | | exact H8].
    eapply fk_shD; [exact HFK | eapply amem_subD; [exact A0 | clear - HFK' HKF; lia | clear - HFK' HKF; lia | clear - HFK'; lia]
                  | clear - HFK'; lia | clear - F0 HKF; lia].
  - destruct TB as (T1 & T2 & T3). pose proof HFK as (_ & _ & FI & _). unfold IMG6A_HI in FI.
    split; [|split].
    + eapply shz0_agree; [exact Hag | | exact T1].
      eapply fk_shD; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
    + eapply shz0_agree; [exact Hag | | exact T2].
      eapply fk_shD; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
    + eapply shz0_agree; [exact Hag | | exact T3].
      eapply fk_shD; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
  - intros P' len' HP1 HP2 Hpos.
    pose proof (WIN ltac:(clear - HP1 HP2 Hpos; lia)) as (AIN & _).
    eapply shz_agree; [ | exact Hpos | exact Hag | | exact (HI P' len' HP1 HP2 Hpos)];
      [clear - AIN HP1; unfold amem_rng, SHB, HIGHMEM_LO in AIN; lia |].
    eapply fk_shD; [exact HFK | eapply amem_subD; [exact AIN | exact HP1 | clear - HP2; lia | clear - Hpos; lia]
                  | exact Hpos | clear - F8 HP1 HP2 Hpos; lia].
  - exact (rwin_growA m m0 _ _ WW G).
  - exact (rwin_growA m m0 _ _ WPB G).
  - exact (rwin_growA m m0 _ _ WOUT G).
  - intros Hl. exact (rwin_growA m m0 _ _ (WIN Hl) G).
Qed.

(** * The kit at the new anchor m0 *)
Lemma dkha_fakeA : forall L LB m0, FAKEA L LB -> agree_out (FrameA.fake_out L) mem m0 ->
  (forall x, mem x <> None -> m0 x <> None) -> rod6a m0 ->
  (* F4: the z_stream's bytes and shadow kept (it may sit in a live fake frame, inside fake_out) *)
  (forall x : word, strm <= bv_unsigned x < strm + zsl_SIZE -> m0 x = mem x) ->
  (shz0 s6a_segs mem strm zsl_SIZE -> shz0 s6a_segs m0 strm zsl_SIZE) ->
  DKHA ROM m0 S p zp ds flush ra sp K FR.
Proof.
  intros L LB m0 HFK Hag G Hrod SBY SSH.
  pose proof (fake_regsA L LB HFK) as (D0 & D1 & D2 & D3 & D4 & D5 & D7 & D8).
  assert (AGS : agree_out [(0, strm); (strm + zsl_SIZE, 2 ^ 64 - (strm + zsl_SIZE))] mem m0).
  { intros x Hx. apply SBY. cbn [in_franges] in Hx. pose proof (bv_unsigned_in_range _ x) as R.
    unfold bv_modulus in R. cbn [Z.of_N] in R. lia. }
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HA as [[HL0 Hret Hzr Hfl Hwf Hrom Hroml HK] Haf Hal Hfr Hhi].
  pose proof (DeflSlow6_1_free.wf_wlen _ HWF) as Lw. pose proof (DeflSlow6_1_free.wf_plen _ HWF) as Lp.
  pose proof (DeflSlow6_1_free.wf_hlen _ HWF) as Lh. pose proof (DeflSlow6_1_free.wf_blen _ HWF) as Lb. pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  constructor.
  - constructor.
    + destruct HL0; constructor; try assumption.
      eapply Forall_impl; [| eassumption]. intros [b k] Hb x Hx. apply G. exact (Hb x Hx).
    + exact Hret.
    + pose proof Hzr as (Zsc & Zar & Ztl & ZwA & ZpA & ZhA & ZbA & Zzs & Zzi & Zzo).
      unfold ZR6a, ds6a_windowA, ds6a_prevA, ds6a_headA, ds6a_pendA, zsl_outA6a in *.
      unfold ds6_SIZE in D1. unfold zsl_SIZE in Hstrm.
      split; [eapply dsl_scalars_agree; [exact Zsc | exact Hag | unfold dsl_SIZE; exact D1 | lia | unfold dsl_SIZE; lia]|].
      split; [eapply dsl_arrays_agree6a; [exact Zar | exact Hag | exact D1 | lia | lia]|].
      split; [exact Ztl|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D2 | lia | rewrite Lw; lia] | cbn; lia | lia
                                      | rewrite Lw; lia | exact ZwA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D3 | lia | rewrite Lp; lia] | cbn; lia | lia
                                      | rewrite Lp; lia | exact ZpA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D4 | lia | rewrite Lh; lia] | cbn; lia | lia
                                      | rewrite Lh; lia | exact ZhA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D5 | lia | rewrite Lb; lia] | cbn; lia | lia
                                      | rewrite Lb; lia | exact ZbA]|].
      split; [eapply zsl_scalars_agree; [exact Zzs | exact AGS | intros y Hy Hin; cbn [in_franges] in Hin;
                                          unfold zsl_SIZE in *; lia | lia | unfold zsl_SIZE; lia]|].
      split; [eapply zsl_input_agree; [exact Zzi | exact Hag | exact D8 | lia | lia]|].
      eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D7 | lia | lia] | cbn; lia | lia | lia | exact Zzo].
    + exact Hfl.
    + exact Hwf.
    + exact ((proj1 Hroml) mem m0 Hrom (fun x Hx => Hag x (fun Hin => fake_noimgA L LB _ HFK Hin Hx))).
    + exact Hroml.
    + exact HK.
  - exact (af_fakeA L LB mem m0 HFK Hag G SSH Haf).
  - exact Hal.
  - exact Hfr.
  - exact Hhi.
Qed.

(** * DI at the new anchor after the call: m1 and the anchor take the call's bytes on fake_out *)
Lemma di_fakeA : forall L LB Kc m1 m m' X X',
  FAKEA L LB -> DI m1 m X -> 0 < Kc -> Kc <= K - 336 ->
  ZR6a m' S p zp X' -> rod6a m' -> ROM m' -> (forall x, m x <> None -> m' x <> None) -> lzk X X' ->
  agree_out (ZRFo Kc S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X')))) ++ FrameA.fake_out L) m m' ->
  agree_out (FrameA.fake_out L) mem (mfrS L mem m')
  /\ (forall x, mem x <> None -> mfrS L mem m' x <> None)
  /\ rod6a (mfrS L mem m')
  /\ DeflKit6a.DI ROM (mfrS L mem m') S p zp ds sp K FR (mfrS L m1 m') m' X'.
Proof.
  ltac2:(KReplay.run1z (kr_t_DflA6a_9 ()) [] "#/+Pp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g020cg004[S10g0229O1g004=S11g0000S12g000SS13g0011S14Q!s%1g001VS15O1O1S16O1S17O1S18O1!s9%9O1S1:g002;Q12Q13Q17!s@%;O1S1<pB1!t7$=Q!s%$g002]S1>Q1>g023Nf7f6O2g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006LS1@f5f4f2O<g00lmS1Ag00jWS1Bf7!sy$HgS1Cf8g00ICS1D!s`&:SS1E!uY2;1S1F!s4$!s+%!ue&GO1S1H!u`%!uf'IO2S1JO2g024jS1Kf6!tw0f4O5g00_IS1Lf7O1!uH%f8O1Q!vD$d=S1Mg00EVS1NQ1<f;f0!w[$dVS1OQ!vS%PO3O1Q1MQ!sI'1O1Q!s<%!vm%i201xpB1120g026@f9f8!ui$``S1Qg027LS1Rg01NaQ11Q11O2S1Sg027iS1Tf>p,1SQ1D!vo$Q!uI%U!u9,:g00J=S1Vg00J]S1WQ!yE$g_S1Xg00D>S1Yf9!v/$2O1O7g0296S1Zf@O1O3f<f;O3f8Q!x=LQ1@f>f=f;!x8$7cS1[g008>S1\g009?S1]Q!wy1!wq-!s++!s//!s5+!s8%!x=&^O1S1_!x=/O1S1`!s,%a!s>1O1S1b!tD:FQ!sT7c!tr=!s/%`!sZ3!s^%dg00;V!v=>O6S1e!vc1g00<gS1fg00=DS1g!sW$O1!tP$!}Z$hO2S1if>f<O;Q!vm$>cS1j!wWN?f>g00@4S1kf<!z`$ANS1l!s2&BfS1mf<O1Q1Yf<O1O?Q1[!zm$1g00F0S1n!sD%n!ti&O3!sG/GJS1o!sG%o!sG-N!zk$g!s?%!uK'O3O2O2O2!sf$QQ1ZfC!|e$memg02:JS1pfC!s6%f>O3S1q!t:&:!|P+!sD&0!|T+S1r!sC+Q1pfE!sH&@f1O4!|x0!|s%!sv$LQ1qO1!{=+Q1q!vaAQ1pfCf@f>O3!wO$<!u>%f0Q1\Q1]Q1bQ1cQ1dQ!xL3Q1i!s]$;!tE$!w{OBfAQ1kf?O1Q1l!s,%m!s,%Yf?!wl0Q1n!s?%!wg6Q1o!sB%!wb7?!wb<!twOCfBQ1kf@!tw%!s,$m!s,%Yf@!tw4@!tw>@!tw;@!tw5!yY,G!yY'Q1pfG!xl&BO3S1s!yT,!y:1I!sL&D!y:Bs!y:0s!y:EGfDfBO3fBf@!y:/!vmOEfDQ1kfB!vm%!s,$m!s,%YfB!vm4C!vm>C!vm;C!vm:!s{'D!s{>D!s{;D!s{3!wh,K!wh/K!wB&FO3S1t!wh;!vJ&fH!whBt!wh0t!whEKfHfFO3fFfD!wh/!uq'F!uq>G!uq;G!uq8!s]'H!s];H!s]1!vN,O!vN/O!v$&JO3S1u!vN;Q!sL&L!vNBu!vN0u!vNEOfLfJO3fJfH!vN5ofJ!uS;K!uS1g02;e!#6$CNfLf=O<Q1[g02<jS1v!sY/fN!sR'fLO8!sK%>5S1wQ1]!sB%fLO4!s>%??S1xfLO1!s5%@VS1y!sM'p!sM&!w4$!tT&fN!vx$g00c9S1z!su%g02A_S1{!w;&zfNg00mIS1|p,1pO1Q1iO3!wS2fP!#Ch3!wH%!vZ%!s$'!sw$!uT1O!uT+M!uT$Q!uO%!s=$fM!u$&xfM!uJ$Q!uE%O!sV&!uE4O!u&+!sf$Q!u;-OQ!u6@Q!u6F!zi,T!zi/T!tK,S1}!zi;V!sL&Q!ziB}!zi0}!ziETfQfOO3fOfM!zi/!w+1Q!w++O!w+/R!w+$P!w++P!w+/R!sV$P!w+5R!vs+R!w+3R!w+AT!w+K!tl$S!tl$Q!tl+Q!tl/!uD%Q!tl5S!t[+S!tl3S!tlAU!tlD!xp,X!xp/X!tI,S1~!xp;Z!sL&U!xpB~!xp0~!xpEXfUfSO3fSfQ!xp/!vb$U!vb$S!vb+T!vb/V!vb$T!vb5V!vQ+V!vb3V!vbAX!vbIxfU!tW/W!tW$U!tW5W!tF+W!tW3W!tWAY!tWB!x9,\!x9/\!tG,S20!x9;^!sL&Y!x9A20!x9/20!x9E\fYfWO3fWfU!x9/xfW!vM/Z!vM$X!vM5Z!v<+Z!vM3Z!vMA\!vMG!tK$[!tK$Y!tK5[!t:+[!tK3[!tKA]!tK@!wp,`!wp/`!tE,S21!wp;b!sL&]!wpB1!wp01!wpE`f]f[O3f[fY!wp/!vA$]!vA$[!vA5^!v0+^!vA3^!vAA`!vAH!t6'_!s}+_!t63_!t6Aa!t6>!wO,d!wO/d!tC,S22!wO;f!sL&a!wOB2!wO02!wOEdfaf_O3f_f]!wO/!v+-a!us+b!v+3b!v+Ad!v+Czfc!sy3c!syAe!sy<!v},h!v}/h!u<&cO3S23!v};j!sL&e!v}B3!v}03!v}EhfefcO3fcfa!v}/zfe!uo3f!uoAh!uoAzfg!sfAi!sf:!vU,l!vU/l!v/&gO3S24!vU;n!sL&i!vUB4!vU04!vUElfifgO3fgfe!vU1i!u\Al!u\:fV!#SVPlfkQ1kfiO1Q1l!s,%m!s,%Yfi!#SV%g00P3S25Q1]flg00Q6S26!tj'EQ15O1g00R>S27g00R]S28!s8$S<S29Q11Q1kfjO1O2g00TNS2:!s:/O7Q1[Q!t',U`S2;!t'-!#hr'2<Q27!s%$8!s6%=Q!t+&l!sp%Q!t#&l!t#9VfS2>!t#&2<Q!se,m!se1m!se-g00WlS2?!sj'Y7S2@!sj%!vn&1SQ1Y!sX$6!sV%Z=S2A!sV$!sH$!sD'!#N7$0[FS2B!sA23!sA%\bS2C!x$Nmfl!sh'<g00^7S2D!sL$!vy&!v#&!uG&!sQ'5O!#B?'!#3P-q!{y/q!{S&lO3S2E!{y;s!sL&n!{yBE!{y0E!{yEqfnflO3flfj!{y-!x7%nQ!z83!y$'!x<'kfl!x</!s5&!x{/oQ!yw+!xv0lfm!y]1m!s`6!yX:!s`0m!s`0?!s`&!yN7m!yN&Q!yI%o!y-+m!yI&Q2B!s<2!wT$!y?Ppfo!sc'<Q!y:-mO!u\'!u%&!sL'!y:4!ut%p!vV<n!vV1n!vV3p!vV<!s`0m!s`0?!s`&!vV7n!vV1p!v@+n!vV-!s<1!vVUqf!sc+!vV0nO!u\'!u%&!sL'5!|h7u!|h/u!|B&pO3S2F!|h;w!sL&r!|hBF!|h0F!|hEufrfpO3fpfn!|h4r!xL<p!xL1p!xL3s!xL<q!xL1q!xL3s!xL9q!xL1s!x6+q!xL-!s<1!xLUtfs!sc'!xL0q!xL%!s,$!u%$!sL'5!{z7t!ur<r!ur1r!ur3t!ur9r!ur1t!u\+r!ur-!s<1!urUuft!sc'!ur0r!ur%!s,$!u%$!sL'5!{>5y!{>/y!zp&tO3S2G!{>;{!sL&v!{>BG!{>0G!{>EyfvftO3ftfr!{>4v!wh<t!wh1t!wh3w!wh9u!wh1w!wR+u!wh-!s<1!whUxfw!sc'!wh0u!wh%!s,$m!s,%!sL%!wh0!u6%x!u69v!u61x!tx+v!u6-!s<1!u6Uyfx!sc'!u60v!u6%!s,$m!s,%!sL%5!yv3}!yv/}!yP&xO3S2H!yv:p+01@!sO&z!yyBH!yy0H!yyE}fzfxO3fxfv!yy/!w/$z!w/9x!w/1{!vq+y!w/-!s<1!w/U|f{!sc'!w/0y!w/%!s,$m!s,%!sL%!w/-!tf%|!tP+z!tf-!s<1!tfU}f|!sc'!tf0z!tf%!s,$m!s,%!sL%5!xm0p+01B!xp-!s6$!xJ&|O3S2I!xs>D!sO&~!xsBI!xs0I!xsD!tS$f~f|O3f|fz!xv/!vh$~!vR+|!vh,!zT&!s?&}!vkWp+01A!sn$!si'!vq0}!vq%!s,$m!s,%!sL%!vq+!tT%A!tT+~!tT[!sn%!si'!tT0~!tT%!s,$m!s,%!sL%5!xE2F!xE2F!tK&+01AO3S2J!xH>H!sR,C!xKBJ!xK0J!xKHF!t#$!tX&!s,$f~!xT/!uu$C!ve'!sN%!vhZEp+01D!sl&B!vk2!s:&Q1l!s0+m!s0+!sX+!vw&!tHS!u[$E!sn&C!tH6C!tH+C!tH+C!tH+CO1O5!x?0J!x?2J!wk,EO3S2K!x?>L!sR,G!x?BK!x?0K!x?HJ!t#$!tX&p!w='C!xB/!v\RH!sx$!v&&E!v\$!tn$!sB$O1Q1[!sv&!s6+Q1Qg00agS2L!u&C!s{$FO1O8p+01I!sj%!v[%z!s3$!$?p&p,1KO2S2M!s/$!#[c2!up$!#g-@!x`1G!x`+G!x`+G!x`+G!x`4N!x`2N!x4,IO3S2N!x`>P!sR,K!x`BN!x`0N!x`HN!t#$!tX&!vd+G!x`'!t5%f0!wx&J!wx2K!wx'Q!wsJI!ws'!su$K!ws/KQ!we>M!#kmB!tb,L!tbSJ!tb'!se&!tb-L!tb?N!#i;>!yG1K!yG+K!yG+K!yG+K!yG4R!yG2R!xs,MO3S2O!yG>T!sR,O!yGBO!yG0O!yGHR!t#$!tX&!vT+K!yG3!wV,N!wVSM!wV'P!t9$!wV/O!wV?Q!#pqD!tPJN!tP'Q!tU$!tP/P!tP?R!#kQ<!x~1O!x~+O!x~+O!x~+O!x~4V!x~2V!xR,QO3S2P!x~>X!sR,S!x~BP!x~0P!x~HV!t#$!tX&!vR+O!#3G4!wDLP!wD'!s|$R!wD/S!wD?U!#ooAp+01T!sg?V!#op:!x'1S!x'+S!x'+S!x'+S!x'4Z!x'2Z!wW,UO3S2Q!x'>\!sR,W!x'BQ!x'0Q!x'H!tn$W!tX&!s,$!u9%!x'4!v[$V!v[?Y!v[IV!v[+V!v[+V!v[+VO1O5f!sZ3W!sZ+W!sZ+W!sZ+W!w7+NQ1!#iM+p+01XO1O2Q1fQ2<!$A},2S2!yk'!sX/l!sX-!$BQ6!#XV&!sM-o!sM2g00e8S2Sg00fFS2T!tp&XO1O1Q!s5%!sW&1S2U!t'-g00I`S2VQ1VQ1W!t6$X!sc/O2O1S2Wg00i:S2!sA0S2YO2Q!sa5!t7'O2S2ZO1S2[Q2!s?0S2\O2S2]!tU&CQ1BQ!sr$1CQ2[Q2W!xr%O!#Vf0p+01_!{72_!zc,ZO3S2^!{7>a!sR,\!{7B^!{70^!{7H_!t#$!tX&p!{H'X!#xy-!y<4Z!#]n$!y&<[!y&I[!y&9Q2SQ!xx+[!xx%!xi/Q!xd8[!xd,_Q2!s<0S2`O2Q!w~2`!w~,_!w~4!uH4\!uHI\!uHF\!uHK\!uH,a!uH,!s<$S2b!uH5b!uH,a!zF:c!zF2c!yr,^O3S2c!zF>e!sR,`!zFBc!zF0c!zFHc!t#$!tX&!s,$!ud%!zF:!w\$^!w\I_!w\F_!w\K_!w\,d!w\,!s<$S2e!w\5e!w\,d!y|>!vv%!twF`!twK`!tw,f!tw,!$e8$2g!tw5g!tw,f!yS8g!yS2g!y#,bO3S2h!yS>i!sR,d!ySBh!yS0h!ySHg!t#$!tX&!s,$!ub%!yS:!u&&!w3Ec!w3Kc!w3,i!w3,!s<$S2j!w35j!w3,i!y&2!tN/d!tNKd!tN,k!tN,!s<$S2l!tN5l!tN,k!xY6k!xY2k!x,,fO3S2m!xY>m!sR,h!xYBm!xY0m!xYHk!t#$!tX&!s,$!u`%!xY0!vb/f!vbKg!vb,n!vb,!s<$S2o!vb5o!vb,n!~44!t/7h!t/,p!t/,!s<$S2q!t/5q!t/,p!wi4o!wi2o!w=,jO3S2r!wi=21!sR,l!wiBr!wi0r!wiHo!t#$!tX&!s,$!u^%!}D4!vC7j!vC'!v@,!s9&!v=3!sE'k!sE&!vI%!sx5!sF&!s&$2!sf6l!sfBl!sf,!wH/23!wH123!vt,nO3S2s!wH>5!sR+20!wHB!$i:/2s!wHG23!t#$!tX&!s,$!u?%!wH-!uz1n!uzBo!uz,g00k5!#cYB5flushp,2ra!tm/p,2HH!#cW%[Q1Cp,1K!sF$!tI$!s0$g00lPQ2<Q1E!$y80!$y2'2tO1S2u!t`$1S2vO2S2wO2O2S2x!t$+Q1Bp,1S!uI&!$UR%E!$x_6!$zJ-GO1S2y!t$%!s$22Q!t3'z!t3'A!va$!$8<%!t8'!$8M+2RO2S2{!s^+|!tk/!$/2'!s^,;!s^0}!s^+~!s^1>!s^3!$#c&!#Nt%!#:o'2S30O2S31!sp'32!sp0!$CD&!sp+!$CU-2S33!s^+4!tP1@!tP3!s7&!w#3!wo$35!va536!sw/g00nVS37!yV$!s}-!s8+Q2]O2S38!se+9!sb/o\S3:!sb-A!sb$!s8'!#>1%2U!~[$!sg';O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3B!~L%2xQ3B!t=$!~U'8!~U28!~%,3O3S3C!~U>:!sR,5!~UA3C!~U/3C!~UH8!#3a$!tX%!~f+1!#nK-!uE'2zQ3A!uN0<!uN2<!tz,7O3S3D!uN>>!sR,9!uNBD!uN0D!uNH<!t#$!tX&!s,$!u_$!uN/!uE'2|Q3@!uN0@!uN2@!tz,;O3S3E!uN>B!sR,=!uNB!$Ds/3E!uNH@!t#$!tX&!s,$!u_$!uN/!uE'2~Q3?!uN0D!uN2D!tz,?O3S3F!uN>!#{X+2A!uNB!$=Y/3F!uNHD!t#$!tX&!s,$!u_$!uN/!uE'32Q3>!uN0H!uN2!#}$+2CO3S3G!uN>!#xg+2E!uNB!$7i/3G!uNHH!t#$!tX&!s,$!u_$!uN-!uE+34Q3=!uN0L!uN2!#z7+2GO3S3!$3;=2!#uU+2I!uNB!$3>/3H!uNHL!t#$!tX&!s,$!u_$!uN/!uE'36Q3<!uN0P!uN2!#v}+2KO3S3!$/n=2!#q\+2M!uNB!$/q/3!$/qG2P!t#$!tX&!s,$!u_$!uN/!uE'39Q3;!uN0T!uN2!#s++2OO3S3!$+t=2!#n++2!$u|A3!$+t/3!$+tG2T!t#$!tX&!s,$!u_$!uN/9Q3;g010a!#C0]AO<Q1A!s3$1KO!#LL,1n!tO$O!s0'R!#Yr01o!sE+o!sE7g!sE+g!sE6!#bG,2Q!#=i$!#h]&!sS&2!sU6l!sU-n!s|=m!sM-o!sM;g02BgS3K!tP0!tz+Q1h!tP-!#Px,!sR$1!s5,RO1!t'2!#L^5!s[%O2O1S3L!#H^'!s<%S3M!#hw7!t&+!s\$N!s\,!s<'!tB%CQ1BQ!si$1CQ3NQ3L!y5%!s$1!{Z0Y!{Z2Y!{-,TO3S3!#|4=2[!sR,V!{ZB!#|4/3!#|4G2!uW$V!tX&p!{k'R!#q/'+02H!z]0S!z]+T!z]7T!z]+U!z]7T!z]+U!z]=T!z]4U!z]?T!z]-U!z]=T!z]-!sM8!zX%T!zX1U!zX?T!zX1U!yt%P!z[DT!y},Q!y},!s<$S3R!z[;U!s\,S!s\,!tC&TO2S3U!za0R!za&SQ3Q!za<!x%-U!x%+V!x%7U!x%+V!x%=U!x%4V!x%?U!x%-V!x%=U!x%-V!x%=U!x%1V!x%63P!wu,V!#3O23U!w?9V!w?,V!w?,V!~t6T!w9&VQ3SO!~rA]!~r2]!~F,XO3S3!%$g&!~r7!#u>+2Z!~rBW!~r0W!~rH]!t#$!tX&!s,$!uf%!#\W2!wW%W!yM+X!yM7X!yM+Y!yM=X!yM4Y!yM?X!yM-Y!yM=X!yM-Y!yM=X!yM1Y!~P?X!~P1Y!}3%X!t%0!yY7!#|'+3Y!yY,!#{~$3Z!~P;Y!s\,[!s\,!tC&\O2S3!#`I/!so$1CQ3[Q3YO!~N?!u_,!s0$Z!w`=Y!w`4Z!w`?Y!w`-Z!w`=Y!w`-Z!w`=Y!w`1Z!~/7X!wT,Z!~/4]!vv9Z!vv,^!vv,Z!~/6\!vp&^Q3[O!~,?a!~,2!$#E+2\O3S3_!~,>!#x}+2^!~,B_!~,0_!~,Ha!t#$!tX&!s,$!ud%!~,4!w'$[!y++\!y+=\!y+4]!y+?\!y+-]!y+=\!y+-]!y+=\!y+1]!}f?\!}f1]!|I%`!}fD!#~c+3!#~c+!s<%S3b!}f;]!s\,c!s\,!tC&dO2S3e!yt0!$#A%3cQ3a!}d=!w?/]!w?4^!w??]!w?-^!w?=]!w?-^!w?=]!w?1^!}E7`!w3,^!}E4e!vU9^!vU,!#|A+!s<+!vO/d!vO&fQ3c!}C>e!}C2!$&B+2`O3S3g!}C>!#|m+2b!}CBg!}C0g!}CHe!t#$!tX&!s,$!ub%!#|A9!xc$_!xc4`!xc?`!xc-a!xc=`!xc-a!xc=`!xc1a!||?`!||1a!{_%h!||D!$&2+3!#}}+!s<%S3j!||;a!s\,!#}3+!tC'lO2S3m!yS0!#~[%3kQ3i!|zBl!sp'!vf'b!vf=a!vf-b!vf=a!vf1b!|K7h!vZ,b!|K4m!u|9b!u|,!#|M+!s<+!uv/!$$'%3nQ3k!|I<i!|I2!$,8+2dO3S3o!|I>!$$]+2f!|IBo!|I0o!|IHi!t#$!tX&!s,$!u`%!|I:!x2$c!x2-d!x2=d!x2-e!x2=d!x21e!{r?d!{r1e!zU%p!{rD!$,I+3q!x>,!$,I$3r!{r;e!s\,s!s\,!tC&tO2S3u!xz0r!xz&sQ3q!{p@m!sn'!v='f!v==e!v=1f!{I7p!v1,f!{I4u!uS9f!uS,v!uS,f!{I6t!uM&vQ3s!{G:m!{G2!$/~+2hO3S3w!{G>!$+;+2j!{GBw!{G0w!{GH!t#%!tX&!s,$!u^%!{G:!sU$g!wa-h!wa=h!wa1i!zx?h!zx1i!y[%x!zxD!$0V+3y!wm,!$0V$3z!zx;i!s\,{!s\,!tC&|O2S3}!xQ0z!xQ&{Q3y!zv=!ul%i!ul1j!zO7x!u`,j!zO4}!u&9!$/s'S3~!u&,j!zO6|!t|&~Q3{!zM731!zM131!yy,lO3S40!zM=3!$/@+2!%<:A4!%U~/40!zMG31!t#$!tX&!s,$!u\%!zM9!w8%k!w81l!y~?l!y~1m!xa$41!y~D!$2W'S42!wD,!s<$S43!y~;m!s\,4!s\,!tC&5O2S46!x$/!so$1CQ44Q4!y|32SQ4!u/-n!yM346!tQ9n!tQ,7!tQ,n!yM545!tK&7Q44!yK65!yK2!$4e+30O3S48!yK>7!sR,2!yKB8!yK08!yKH5!t#$!tX&!s,$!uZ%!yK0!xt/o!xt030!vk3!vh7!sL&!vh$9!vh+!s<%S4:!xq:31!s\,;!s\,!s<$S4<O2S4=!wL0:!wL&;Q49!#3m24=!t292!t2,>!t2,2!xR6<!t+&>Q4;!xP49!xP29!w|,4O3S4?!xP>;!sR,6!xPB?!xP0?!xPH9!t#$!tX&!s,$!uX%!~u4!v=73!v='!v:,!s9&!sV94!vm,@!sY,!s<$S4A!vp2A!vp%!sl55!sl,BQ4@!w4+!s]$2!sL2!si96!u/+4B!wr2=!wr2=!wF,8O3S4!$4$=3?!sR,:!wrB!$4$/4!$4$G3=!t#$!tX&!s,$!uB%!wr-!uz17!uz?!&:-'!sB68!sB'O2g01Z?S4D!sF$n!tP$O1!s3$N!s90f0O3i211zpB0121fUQ!$V1'p+02cO6!sX09O!&#%0!t//;!t//!#SA,3;!uD%fQ2<f0O2S4EO3!t=&J!t=1d!t=+!sf/:!zY%R!t>2<!t>6l!s?&O2f0!t3+G!t31e!t33l!ts-!uR5op!yu%!v[-!s9'!t2-TQ!$?C'p+02b!vV,o!tz+o!t&9>!u>6m!s?&!u>0E!t21c!u>3m!te&O2!t:7gp+03?!u>0!s9'!t2-RQ!&$g'!xn2g!tz+g!t&9@!u>53K!s?&!xn$f0Q1hO2S4F!t=+C!t=1!xn3!sf%?!sf%i!t>%!#:V,3A!#42$GQ2SQ!#>R%G!{8%21a!t1$2f@Q2Up+01K!t&%!se/@O!$R]'!u?%!#5U7B!#6,4!s9&S4H!uh,4H!ve-=Q2]p+01H!uG,!t%7A!t%5!s9&Q2]O3g02DFp,1!&2u%!#3t$!#3f$!#3y0HLO8Q!%1E&!~y8C!#3=+1Q11g01g:S4IQ1Tp+0!$0i$Q!&GB,p+03Ff1O7!}g%J!}/0G!sl%4Ig017ZS4KQ1Sg01PTS4L!t,%Q1DQ1Up+03LO2!s,%4S4MQ!sQ$Q!sL'p,!s^$j\S4NO4S4O!sF2!$JM+4EO4S4P!sF4;!sF0Q!sF4!$Iu3+03H!u~$4!sR3!$IW+!#G^%!$8|$h!sR7!$IK&g01XYS4RO4S4S!sK3!$Hq'f3O4g01;PS4TQ1SO1S4UO3O3O3S4VO3S4W!s4%O3f2O2!yW&0!#4b/30O6Q4I!u&4!w+'K!w+%K!ty,!vj=2!t}$X!vj<!sF%Y!vjHG!vjKG!vj4!vN>!sL$!vA&!s$,f1O2!#66/H!zE'!v5<M!v5%MO4S4Z!v84!uy+!ub=!yn%[!uVEI!uVO4!uV+S4\O3S4]!u\-3!xq/!#8=-m!xq0M!uEW30O4S4^Q4V!t?-2!vu,!uA,!vu@N!vu%!}j$_!tVF^!v^<4FO4S4`!vRF5!vR-a!y,04!vO/g!vO<Z!tw`1iO4S4bQ4\!tJ03O2g0169S4c!sU$!#6u3I!#Fs+dO2!#8Y$f5Q4dO3S4eeQ4eg013lS4f!s`3K!#9Y&gO1S4h!#DR%1VQ4g!s>%iQ4fQ2ZO1S4j!#Dp&[O2S4kQ!st5L!st'lO1S4m!st-l!s>%ng014QQ2<Q2vO2S4o!$Za&<O2S4p!t/'vO2!s?'w!%'X&S4q!s/'r!sN'!s\$sg0159S4tg015U!t&%f1O3pB0000i232H!#=;$3S4uQ4sQ4t!sf'!t'+pB1!sF$vp-0!w['!s%X4Kg018:S4wg018fS4xg019RS4y!#;U$:;S4zQ11!%tU&!s%8=!ve$!s$$S4{O1S4|O1S4}O1S4~O1S50O2S51Q!s{$Q!sv%4~O2S52!s:1}O2S53!s4&28O2S54!yj%g01:dS55O2S56Q4KQ4wQ!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/V4x!#4c/27Q50O1O!#4y1|O2S57!s4'{O2O3S58O3Q!#4r$9!s|'!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/PTQ4wO1!#H~-!s$~!s$~!s$~!s$~!s$~!s$PQ10!xv$g01<0S5:Q11Q!s+4g01<NS5;Q11f@O2f8g01L`S5<Q11O1O4f4Q!sC%<O2O4S5=f2!sk1!sC$BO2S5>f:!s5&CO2S5?O4f6!s7&>O2S5@O4O4f!tR6!sK&AO2f9Q!tH,5!s>&=!tH%Af3!s[1!sO%f;!sM&DO2O4f7!s4&?O2S5BO4O4O4g01<lS5C!sV$g01=JS5Dg01=nS5E!s;'>YS5Fg01?8S5GQ5Gg01?XS5Hg01U8S5IQ!sQ&Q5FQ!sG$Q!sB$RCS5J!sB:@8S5K!sB;\S5L!wF%CTS5M!uH$M!s7%BQS5!#hH$5O2S5Og01AGS5P!s9$IO2S5QO3S5RQ!sL&!%-#$6O1S5SO1O2S5TO3S5Ug01D7S5V!sN'!%/R%2S5W!v3$C4S5XO7Q!ts9Q!tn$Q5Wg01AjS5Yg01H=S5Z!s<$UQ5TO3O4Q5XO7O7Q!v?9Q!v:9!t@B!t|%6O2S5[Q5VQ5W!t6&!txCQ5YQ!tn&[!sm'GO2S5\!ty-S5]!t|v^O2S5^!t|[^g01SKS5_!s4$!xW$2<O2S5`!t-&2tO2S5aO3S5b!uB0c!uBv7O2S5d!uB[dQ!tq2e!tqu5SO2S5f!tq0S5g!ttNfQ!w3&!w$'1HO2S5hO3!u20i!u2u2yO2S5j!v}[j!u/'!u+%_O2S5k!yJ&1hO2S5l!u:2m!y9vFQ1^O1S5nO2S5o!uB[o!su&35O2S5p!u+0q!w@vuO2S5r!yL2s!u#Nr!#6q+5n!#6I$t!u+-g01i[!sr7O5S5uO7!s$1Q1OQ5GO1Q5D!uHV!x_%BO2Q!#8/-!td'v!wS'!t2`!uk%tQ5vO3g01TQS5w!s<'!t@%8O2S5x!y+-7!tN%yO3S5z!tShT!uW$M!tC-4!#:f'{Q!#;Q$|!t84!yRn!tI%OQ5{O3S5}!yU2~!yUN}!sj$!yE+!tt<!#:?<!#8=<!#6d<!#4r<!~x=!}4T!|TRz!|D1RgS60!se7fFO6!|F3O8!s$%g01D^!s[,HO2S61g01E@f0f2Q4cg01F2S62g01FRS63!#nE$!s6$G2f0f2O2Q63O3dg01G^!|^%f1O3O4S64i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#qU$8i294__x!$%X$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x10!s5$@i2A!s5$!t\%Ai2B!s5$!t]%Bi2C!s5$!t^%Ci2D!s5$!t_%Di2E!s5$!t`%Ei2F!s5$!ta%Fi2G!s5$!tb%Gi2H!s5$!tc%Hi2I!s5$!td%Ii2J5__x2!td%Ji2K4__p!tc%K!#o<ag01U\S65!$;O&DQ1Df0!#GE$66fAO2S67!xP$1Af2Q2VQ67fA!$A=%!s]'f3f2O2S68!sK'f3f!$F/%S69!sM,5!so/f5!$77%6O2S6:!sU';!sU,!tF0f7Q!sK,<!sK,8!sK08!sz&!$C/%O2S6=!sR,:!sR0:Q1ff;!#|c$!sR&>!sR,<!sR0<f=!sJ'?!sJ,>!um%@!sM+>fB!sM%g01j?S6!vG&!s$,!#tL$fD!#wp&Q2VfDfEO!sd$A!sd$3Q1Cf!wM$4!wM$!w--!s;$f5O2S6Bf6!tm%6!wZ$Bf!&Hf&!v\-!sH-f7f8O2S6C!sJ19!sJ09!v[&:O2S6DO2S6E!sU1;!sU0;Q!sK%F!sK1<!sK0<!sz&!v]$S6G!sR1>!sR0>Q1ff?!wW&S6H!sR1@!sR0@!zY%!v>1f!v40fBQ2VfCfD!wC'fHO!wU2!#xp'!s+5127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0Q6A!$76+PO1O1f<p+03UQ2\Q2[!%T',4R!%U7,!'QT+!$#\'!$+-&!&Wl,!&p+'!$2=&!$5<,!'=>$;p!%[@&f7fHf>!#~>$Ii2L7__arithpB212Li2M6__sat2!s6$Mi2N!s6%3!s6$Ni2O5cstr1!s5$Oi2P!s5$0!s5$Pi2Q4cstr!s4$Qi2R9heq_olen'!s9$R!$+p5!&'7%!$3k4!$&i=bQ!$+KCQ2]!$2P7S6Jf4O2ei2S2Hx!td$S!s+/Q4IQ1ef1O2S6KepB0!s@$0120Q11Q4JQ6K!$I:01Q!$;8'K!$;86Gf2!$;8%6L!$;8/!$3q3!$,d4!$:;'!$9|HI!$68&!$2Z-!$8M;1!$2ZM!$9D+!$6/2!$283!$1sF!$5SEJ!$5S,!$1R0!$4{;n!$1RV!vI2!$4d/J!$4dCO!$4d$O!z}Q!$4JF6!$:N8!$4G;!us1!$6@Ob!w$6Q4hQ4iQ4jQ4kQ4mQ4nQ4oQ4rQ4uQ!$0F[!#kM$!#y8'52Q!#xb+6M!sE&!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/Q!#xb~!#xb~!#xbp!#uj&!#sP0!#u',;Q11f:O2f6Q!#t_2!#t/,!sL$;O2f7Q!#sk$S6NO4Q!#si%!#]~;!#]'sRQ5yO3S6O!#eXY6O!sg$!#]$~!#]$~!#]$nx!#hL-6PQ!#f-ry!wi$!#c/b!#bLQ|!xJ~!xJ~!xJ+6PQ!#aN9C!#aN8Q61Q64!#`B$!#`6$!#`,$pB012!#]K$!#]B$!#]9$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#]pZ!#]b-66f@O2S6Q!#]X0Qf@O!#X|'!#]7$!#\f$!#\G$!#[y$!#[S$!#[5'!#[+/?O2S6R!sh%!#[&6fAQ1Df2!#Z^62f3O2S6Sf4!t`%4!t`$SQ1Df3!sV&!sZ0f5!sP/f5!#^m$T!sJ17!sJ07!#Yj%8O2S6UO2S6V!sU19!sU09Q!sK%W!sK1:!sK0:!sz&;O2O2S6X!sR1<!sR0<Q1ff=!#Zf'Y!sR1>!sR,!va'!#[%+!sA,!v$$fCO!#ZP@!#ZD~!#ZD-!#Z2$!#Yy$!$YZ4P!$YZ'6Z!#Z:~,1Sf:!#Z:+6!#Z6$D!#Z'$!#Yy$!#Yo$!#Yf$!#Y]$!#YU$!#YB7Q1J!#YAt!v=5J!$[A%6[O1S6\!#Qb;e!#YW8!&dUH3GO1O8!#Z%$]!#Z%36LQ6]!#Z%5!t&JHO1O8S6^!#Z8$_Q!$_S:H!xw,`O!$_S&4Q6`O3S6aeQ6aQ4fQ6[O1!$\U%6\O2!#S>&!#SJ$!#S>c!s%%!#F/$!#SD+!$[X&53!s/'7Q!$[7&!#SZ%b!#Fd&!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/P!#SZ~!#SZ~!#SZ~!#SZ5!$H=/:Q5>!$IP$!s=0>Q5?!$H<$f1Q!#SSG!#Lv?tQ5wQ5y!$3GJ!#NC~!#TY%{Q5[!vN$!#Ps+!$BZp\!$<4Z\Q5^!tf0d!tfpa!tf[a!$BA,dO3S6e!tt0f!ttS!$CeP!t<2g!v2ph!v2[h!v2-j!ye2h!tqpk!tq[k!tq'oQ!$Dy26!$G5pp!tq[pQ5r!tf0j!tfpx!$=y06k!tiN!$AB'4Q2u!#KD$l!#Zc/!#],p6l!tz$t!#6#3!#Z-9!#4a;!#3;<!}_=!|c=!{2=!yY=!x3T!w^Jz!wC,!#\z9E!$?J:!#\|~!#\|IH!s+$I!s+$!$;zaNQ11fAf@O3!#[_/1!$8[$mf3!#XR$3Q2VQ6m!#[z$!$;T%!#[^0!sO+!#[U4!sA,!#[A3!sA,!#[73!sA,!#Z~3!sA,!#Zm3!sA,!#Zm3!uA-f@!#Zk&!#^q9DfC!#^i13f4O2S6nf5!sm%5!v0$n!$:d$6O!v047!sO,!$:G4!sA,!$:33!sA,!$:%3!sA,!$9p3!sA,!$9_3!sA,!$9V3!uA-fB!v0'fFO!v/2!$9I~!$9IO!$9C%6Zf;!#X>5O!%Hb'!#^4~1SQ1@f8!#^7,f7fFOG!#^6F!s+$!$8X8Q!+n#$Q1@O2S6oO4S6pQ!#^Kq6`!%D8;eQ4IQ6^!#]H$q!#]H4_Q6q!#]H0:Q1M!$8N+M!$8N6If4O7g01aNS6rQ19!#]G$s!#]%$t!$N5&2E_S6u!%\f%PO1Q!sR%!tX$vO2g02G=S6wO3S6xp+03@f2!tF$RQ1S!tL&O!tL7Kf6O7!s}&QO1O3!t#&2O2S6yO2S6zg02G]S6{Q6{!vK$[!t#+f2f1O3f0!|>%4If!$8M%I!s?$2S6|!%=E'6}!sI&2!sU$4If1!u_%~O!tw,f3f2!w0%S7!|R&Q70!s_&4!$6}$I!$K@$!t#'g02Hbf2!st$3f1n20010!s#$12!s-%!$MY$0i2T1!#8f$Ti2U1!#8w$UQ!uM+6}!wz%!s+$T!s+$Uf0!vY&Q!vY7Mf8O7S71!v\&S!w[+4O2S7!%k%$!u1$Q71Q7!u3%!sR-7!#5a'!y6+R!t57Nf9O7!t$&5O2S73!sp/TO1Q!s8$6Af0!sp,S!sp7Of:!sp+6O2S74O2f6f0O1i2V3Hin!v2$Vf0O1!t/,UO1Q74O2!xl,!zP$Q6u!x0%Q63O3Q6|!wu&6~!sF,!xs$!sF$!xs&75Q6|!sF,3!$VE'!x:+JH!s|%f0!x8=!x$,11Q75!w}-!ww$!u+$W!wS+8O2S76f1O3!tG+!sJ-76!u8'4D!sC0X!sg+9!wm%!$XO%f0Q6wO3i2W1b!tW$Wf7Q63f0!%Yj$62Q63!sH$!sw'3!s+$2p-0f0Q4tQ6An0112W000!uM$i2X1!#3P$Xg02KjQ6w!ss$6Ag02LF!xF$O2i2Y1HpB212Yi2Z2H!$HL$Z!s+$V!s>%!x',!vY-2!s-$1!#4A$!sR3Q1MQ6zO1e!$>r%Zi2[2H!$Vc$[!#5,&:Q6tQ6xQ1N!'LT$3Lf2!$DN$Mf2O1!x&'!#5M51!%id,!&hR+3Kf0!%id'S77Q6u!#7;,UO3Q6vO2S78!vV%!so,62Q1<f0!so%f3O1!s8%!wy,!}7,3O2S79O2S7:!|P%3!%ko&f3O1n!v;+0000!s41!tf&!tD+!|E%4O!'O=&S7!#=N$Sf0!sJ,!t$%2!sK+p+03Df!&^R$f3f0O!$H1&S!uD2!u2,RO1Q6y!%V8%!w#$!s{+!to97:!v>;+03Pf!%xv'f5!sh;!uY/Qf6!u4,!uV'7;f0!u,2!sz&4!ua0Ff5p+02Vf5!ua/!{L&1!tC%f1O!$Ox$W!sD61!sD3!z:,77!tv0L!'Sh9g0127S7<!%qQ+!&ok1!z?0O3S7=!%qQ=!&ok+3!&ok-S7>!tB/S7!&xM$LQ7=O1S7@!%qZ+7=!%qZGP!t0$!ta&!s,$p+03IO<S7AO2S7BO2g02Le!u65Q7<Q7?Q7B!u7&!|<VTO1Q79!$Ke%!|/Tf0f1!}02y!#5|$!zQ<4!t1+4!zQ:!sP%E!|H%U!#=~&f2!#6/0!y?%!yW1!s:%Q7>!#Br07<Q7@Q7A!xX'[Q1Cg02NFg01]gS7CO1Q6sO2Q1AQ6sg02OKQ7CO1O2O2S7D!{Z0!z7'S7E!xt1F!t%/PPS7GQ!t#2Q2VQ!s<'!'0`/!,/U+!u`$S7HQ!t+3I!u2&!t\'!yQ&S!x},N!za+S7J!#7,27HQ!s;1O2f6Q7FQ!t#4p!~e$!u\,K!sq7!s;2!th7W!th,R!th-L!su7!s;0!zI%G!tb3S!tb+!sh6!sL+T!sL97<!tp6!'b[+3!+if+S7M!tp7!s;5D!|{-!|xI\!|x-W!|xRS7Nf0f8!#B%&!sy'[!}#&S7O!tZ8+03X!}#DS7Pf0f5!|v%f9!s-%!|zMMe!#7S3H!v:,!u-$7!u-&!tt+!t@$4!t@&8!t@aO4i2\3R2'!s5$\i2]3R1!s3%]!#Ds$n211!ul$101!#A?$00i2^2R!#:A$^i2_2R!#@}$_!sX=Q7@ep+03DQ1Kp!$`S&!#O$0O5!+zs$QXS7Qp+03!$,y++03JO!+T8$2RnS7R!sE,!sA$!#9|$xp!$\<&[g02TCS7S!sN'p!sN,g02UYS7T!sA9VmS7U!sA9XAS7V!sA6!+9C$!s?$!+9F7!td&!+9I,!sk&!+-L'!sE$4!+-e$!s?53!#Xr2!#;i+!#<X4O3!#;{G!v_$O!sX'!#</+<f0Q!wC%N!wC/!,#?%!w>%O!w>'M!w>/!+}V%!w9%O!s_'!sI&7T!s<8U!s<8V!s<7!w&+O!w&<M!w&4O!vi/M!w&-!s?4!w&6!ue'P!ue'N!ue/N!ue/P!t{'N!ue/!s<4U!s<8V!s<7!ue+P!ue<N!ue4P!uL/N!ue-!s?43!ygA!'1^+3Q!ygJ!u<$S!sX'+03!y[$O!yg%!vf$R!vf'P!vf/Q!vf/!z-+Q!vf/!s<4U!s<8V!s<7!vf+S!vf<Q!vf4S!vM/Q!vf-!s?4!vf4!uM'R!uM/T!tc'R!uM/!s<4U!s<8V!s<7!uM+T!uM<R!uM4T!u4/R!uM-!s?43!y3?!#>7-!y3J!#V#$!sX'+03!x0%!y3$!vN%T!vN/W!ud'U!vN/!s<4U!s<8V!s<7!vN+W!vN<U!vN4W!v5/U!vN-!s?4!vN2!u>'X!tT'V!u>/!s<4U!s<8V!s<7!u>+X!u><V!u>4X!t}/V!u>-!s?43!xd=^!xd,Y!xdJ^p+03[!sX'+03!t6$W!~q%!v?$Z!uU'X!v?/[!s<'Y!v?/!s<4V!s<7!v?+[!v?<Y!v?4[!u~/Y!v?-!s?43!xU2!t~$\!tR'Z!t~/!s<4V!s<7!t~+\!t~<Z!t~4\!te/Z!t~-!s?43!x=;b!x=,]!x=Jbp+03_!sX'+03!vZ%!x=%!v#$^!uS'\!v#/_!s<']!v#/!s<3!v#+_!v#<]!v#4_!uf/]!v#-!s?43!w}0!tf$`!tP'^!tf/!s<3!tf+`!tf<^!tf4`!tM/^!tf-!s?43!we9f!we,a!weJfp+03c!sX'+03ap+03_!we%!ug$b!uQ'`!ug/c!s<'a!ug2c!ug<a!ug4c!uN/a!ug-!s?4!,ST,!tN%d!tN'b!tN2d!tN<b!tN4d!t5/b!tN-!s?43!w57j!w5,e!w5Jjp+03g!sX'+03e!ue$!w5%!uO$f!uO'd!uO2g!uO<e!uO4g!u6/e!uO-!s?4!,Qe'!t6+h!t6<f!t64h!su/f!t6-!s?43!v]5n!v],i!v]Jnp+03k!sX'+03i!uK$!v]$!u7+j!u7<h!u74k!tv/i!u7-!s?4!,Q>%!s`+l!sG/j!s`-!s?43!uo242!uo,m!uoI42p+03o!sX'+03!sd$k!uo%!ta'n!tH/l!ta-o!s?/!+yK$!&L+%!&MJ,!+wA$11!+jf$p+04!$#l-!+|k0f0!+jf%!sa%oO1O2S7WO!$2z$1f9Q1if^O6!sr,0!sr<Q1i!ss0!+xb&7<!,aD4!v+&6!v_+41O3S7X!vb'Q1i!s;$!tc%;S7YQ1!,_f+Q!sO,!w3@6p+043!t++Z!v&&k!ua&!&UU%!s0$m!s0+Y!v#'?S7!'kT$!$;V$n!sH+!&V#+S7\!sH-o!sH+!&T1+S7]!sE'g!sE+!&SL+S7^O2S7_O2S7`O2!vJ$!,NW/!u|%!#T9,o!,N],!sC,!s?$4S7aQ!#KI'!t8$[!xsGQ1iQ7WO7S7b!uD,!yh/!y,$Q1iO3S7c!sI$QQ1eQ7X!vy+d!s<$z!t_+Q1{O3S7e!s=-!,5,0S7fQ!#u734!&j;+42!#u7,!#n|-43!#n|9S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2fRQ7<Q7aQ7mfN!w2$!vH+7lfJ!sC$bQ7kf!#ik$cQ7jf_!s1$dQ7iQ!$,^+eQ!$,1$g01YaS7nQ1<g02YUS7o!#b:$4!'ou'!u%'4S7p!u_$!u>'4f2!&_j&`1o!|~$`S7q!#b}'48O1!#wl%rQ62Q4cQ62f0O2S7sQ!#|s049!#cP%f0O3S7t!#cQ%!sH/;!$%b%!sH%u!tU,7f5!#eC&f1!s7+!#cy%!#uM3O3i2a1!$5P$af1!t43:!#e{%S7v!#~N%c!t5&6f4O1!#u+%aS7w!s`&7vQ6wO3S7xQ!vd$!tO%4O1!vI+!#g:'5O!&Dn$12`p+03Ef4f3O2!t&+f\f4!$'@'49!zC%!$'@/45f`O7!u|$S7yf4f`Q7!#yN$!#cD$Vf0O3O!$AR$a!#vY10!#vY%a!#dt%!zL27pO3!#5&&8!xf2g02[0S7z!sB5!|'$C!#;''!x[$Q1AQ6vQ!'y5-4R!#Aj$S7{f1!$j`:4!&o_+7|O!$j`&^Q7|O3S7}eS7~Q7}!&J=44!&lP%S80O1S81!&J=+80!s>%!$k,'!sa4!&kw%S83O1S84!sa-3!s>%5!$k\-!u2$g016Sg0179!&JJ&O2Q4peO1S86Q4qp-0!s%5Q!$D1'!$^/%!$[78!$Zg%3!s65;Q11f3O2S87O4S88O4!%|y9!sR'2O2S89O4S8:f!sD+O4O!$[[Dq!$L0C!$I985O6S8;!s[R6O6S8<!s[R7O6S8=!s[R8O6S8>!s[R9O6S8?!s[R:O6S8@!$M`;q!s^;;O6S8A!$Ls2!$LoQKi2b4__p!#4V$bi2c4__p!#3|$ci2d4__p!%bE$di2e4__p!%bD$ei2f4__p!s~%fi2g4__p!t-%g!{:B!~c$!$7l%1Af0Q2V!$LA$!|&$65f4Q65f5Q65f6Q65f7Q65f8Q65f!%`o,!#s$$1Af1Q2V!%%a$O2O2f!%`G%!s$'!#;v,!$G84K!s+$b!s+$c!s+$d!s+$e!s+$f!s+$gS8Bf0!$K3+!$C7,rQ19f:O2S8CO2S8DQ1AQ8CQ38!u>%AO!&xB'!#>F&8C!#5F$8CQ3!u#$S8E!#5j&>!sJ6!$#8$8F!sJ';!sJ52}!sJ%G!sJ'6!sJ6{!sJ%H!sJ%p,1S!sE0!+5+$4N!vQ%S8I!sr'M!sM$S8J!sP+!%Xe&2S8K!u]$!$I:-8Cf8O;!z-$!$H:$!$H4$!$H@E6JQ6y!$Fg%1e!s2%O1i2h3HSt!yk$hQ1MQ7{O1S8LeO5!#:T%!$'8'deQ7<Q7eQ7h!$&6'!uL$!$&,/!#C/&!y1%+03if1p+03>!zL%!$3J&!s{'e!s{%fQ7g!s{+!x;,!t$-!x;%!sw-:!sw9fefV!$k9$!s$,Q7Y!t5%[Q7`Q7<!#F>-!,IxC!#F&'S8M!,I~'!s;+!,@I,!sv&!,A-8!sl-N!,A4'!sl-S8O!so3!,9_8!so-P!,9e'!so0QQ!#T_,41!#RN;oO1O6S8RQ!#Qo,41!#Os-oO1O4S8S!sH$B!sE83S8T!sE$C!#M\J!#MH'!sj+<S8U!+dC03!#M_D5S8VO2S8WO2S8XO2S8YO2S8ZO2S8[O2fFQ7<Q8OQ8[fB!s1$QQ8Zf>!s1$RQ8Yf6!s1$SQ8Xf2!s1$TQ8Wf1!s1$UQ8VQ7<!+xf$41O!+xf/!s6&Q!+lbK!t~$8!uo'O3S8!#OG$!#L1%!+hE&S8]Q7gO2S8^O2S8_!{T&Q7<!tI18_p+03h!tw$\Q8^!#Ja+!t]I40!t]$!#K3$!#GH$Q!#K%/+045p!#K$'8`Q7qQ!#JM$7sQ!#J#$!#IcE+049!#Ib6!#I]'7wQ!#Hp?!sg'!#Ho,2U!#H^$!u_J5!w>%2O2f4f^!#Hg1!#I]27yf4f_!#I4k8`!#I4-!vq0Q!#I-&!s<-Q7{f1Q!#Gv$81Q!#GG'84Q!#Fp0Q!#FQl8:!#F2-!s=&1Q88!#EkF6j!#EkB!#EP<!#E5<!#Dr<!#DW<!#D<<!#Cy<6jQ!#C^d!s+$!$P9$c!s+$d!s+$!$4y$f!s+$gQ!#@i,!#@M'!+GW/!#N44:!#N4&!#<3$!#@u$8EQ8FQ8GQ8HQ!#>|$!#>q0Q6o!sU&!#>mh!$Nw$!$_jt7|!$_j7!#@&+!~:J2!#4s$!#@T$!w2$hQ!#@E68\eQ7<Q8]!#?H/2M!#?B-!#BF$p!#?B'2N!#?B78]!#?B,Q8U!t#$!#]o$8M!+pq18N!#`a/8a!sA-P!#`Z/8!#^^&!'2h-oO1O1S8cQ2UO3S8d!sd,!'1n7o!#TV'8e!%ya+!sk&f!'1t%S8g!#B>&BQ8fO2S8h!v&$[Q8eO2S8iO2S8jO2S8kO2S8lO2S8mO2fd!v_$aQ8mfc!s1$bQ8lfa!s1$dQ8kQ7n!u3$U!'5M'f0!u/$!vV$2Q4c!sE%O2Q8cf^O!#<h$gQ8jf]!s1$hQ8ifg!#Uc5!'II%S8nO!#VC-!#h[$!#V@:!$HE%S8o!s[0!#bN$!#6H3!#63,KQ!&hs5=!&hn1!,mI&2!%BO%Q55O2!%5K+!#6q189!&TI787f3!&TB,!s2:O!%2Ma!%^>$!%2MK!sr@!%ZG${!sr4!tOF!s['!$y2P!w^,1C!&9L&8!#QL$3!%PGBf0!#6T57!$p+'!sB5!'I?+2[p+028fmO5!#64L!#K2/8Ve!#KD2[!#KD$\Q7_f!s1%]Q7^fbf`!sJ+!$V_+!#GfI!~?%<ei2i4ZbA!&&C$ii2j4Zzo!$GR$ji2k4Zzi!s4%k!$G-&!$eS,!s/&!sF$Yi2l4Zzs!sT%l!sTC!s+$i!szEm4ZhA!sz%m!sTEn4Zp!sT&n!sTEo4Zw!sT&o!sTEp4Ztl!sT%p!sTEq4Zar!sT%q!sT+1!sT;r4Zsc!sT%r!sT?212Y!x`%i2s2G!#Dp$si2t3NOT!s3$ti2u3HGm!s3$ui2v3HFo!s3$vi2w3HFd!s3$wi2x5!&0++xi2y5Hrod!t2%yi2z4Kou!&A}$zi2{3Kin!s3${i2|3Kbl!s3$|i2}4Klbs!s4$}i2~3Kh!sA%~i303Kh!s@$30i313Kp!s@$31i323Kw!s3%2i333Kw!sM%3i343KolpB0134i353Kao!s3$5!w721!ye8z!sLH{!w#2!sL9|!sLH~!sLG31!sLH2!t@H}!srH0!sLH3!sL=i364HFK!y4$36i373HIN!s[$7i384HOUT!s4$8!w9Ci395Hstrm!sU$9!tfCi3:3HPB!sS$:!sSE;3HHD!sS$;!sSE<3HPV!sS$<!sSE=2HW!sR$=!sRE>2HS!sR$>!sRE?3Hsp!sS$?!sS?2!sS$@3H!{t&@i3A3H!{t&A!w;EB4E!}u$013B!sTEC3E!$x1$3C!u8ED2Lh!sR$D!sREE2L!uc%E!sREF2Lw!sR$F!v7EG2HC!sR$Gi3H3HGR!s3$Hi3I2MF!s2$I!t?EJ3HAG!sS$J!sSEK3HR!z$%K!sSEL3HR!tn%L!sSC!wcEM2Z!xe%M!sREN2Zi!sR$N!sREO2Zs!sR$O!sREP2C!xb%P!usEQ2C!xb%Q!sRER2C!xb%R!xbES4HGR!s`$3Si3T2MP!s2$T!t4EU2M!}V%U!sREV4Hag!yY%V!sTEW5Hpend!sU$W!sUEX5Hlen!w<%X!sUEY3Har!sS$Y!sSEZ3Hsc!sS$Z!sS'1!vj<[4Elb!tV%[i3\3Eh!s3%\!xyE]3Ew!sS%]!sSE^2H!}Q%^!sRE_2H!#8F$!$eH+0!u6;`3Hag!sS$`i3a2Hk!s2$ai3b3Hg!vQ%bi3c5HROM'!s5$ci3d5Hrod!s5%di3e3HZ!s3%ei3f3HK!v\%fi3g3HK!z#%gi3h3HDI!s3$hi3i3HFK!s3$ii3j2X!sf%ji3k1X!s1$ki3l2m!s=%li3m1!#;>$mi3n2m1!s2$ni3o2!t;&oi3p2L!um%pi3q1L!s1$qo").
Qed.

Lemma disj_appD : forall F G a n, disj_franges F a n -> disj_franges G a n -> disj_franges (F ++ G) a n.
Proof. intros F G a n D1 D2 x Hx Hin. apply in_franges_appD in Hin as [Hin|Hin]; [exact (D1 x Hx Hin) | exact (D2 x Hx Hin)]. Qed.

(* the callee's write set lies in LowMem / HighMem *)
Lemma zrfo_nogapA : forall Kc X olen', 0 < Kc -> Kc <= K - 336 -> 0 <= olen' <= OLEN0 + AV0 ->
  ds_w_size X = ws -> ds_hash_size X = hs -> ds_lit_bufsize X = lbs ->
  forall x, in_franges (ZRFo Kc S SP p zp X olen') x -> x < SHB \/ HIGHMEM_LO <= x.
Proof.
  intros Kc X olen' HK0 HKc Ho Ews Ehs Elbs x Hx.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  unfold ZRFo in Hx. rewrite Ews, Ehs, Elbs in Hx. cbn [in_franges] in Hx.
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
  destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
    [clear - Hx A0 HK0 HKc | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5 | clear - Hx A6
    | clear - Hx A7 Ho]; lia.
Qed.

(** * AF of deflate's frame after the call: the callee's AF, and the stack's shadow below its window from before *)
Lemma af_backA : forall L LB Kc m m' X olen',
  FAKEA L LB -> AF m -> AF6a S p zp X SP Kc 0 m' ->
  ds_w_size X = ws -> ds_hash_size X = hs -> ds_lit_bufsize X = lbs ->
  cs_input (ds_strm X) = cs_input (ds_strm ds) ->
  Z.of_nat (length (cs_out_rev (ds_strm X))) + cs_avail_out (ds_strm X) = OLEN0 + AV0 ->
  0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 336 -> 0 <= olen' <= OLEN0 + AV0 ->
  agree_out (ZRFo Kc S SP p zp X olen' ++ FrameA.fake_out L) m m' ->
  AF m'.
Proof.
  intros L LB Kc m m' X olen' HFK HAF HAF' Ews Ehs Elbs Ein Eout HK0 HK16 HKc Ho Hag.
  pose proof HAF as (_ & _ & _ & _ & _ & _ & _ & _ & H8 & _).
  pose proof HAF' as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  rewrite Ews in B3, B4, B12. rewrite Ehs in B5. rewrite Elbs in B6, B13. rewrite Eout in B8, B14. rewrite Ein in B11, B15.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA) as (Hs16 & HKK16 & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFR. unfold DEFL_FR6a in HFR. unfold HIGHMEM_LO in HHI.
  pose proof (fake_apartA L LB HFK) as (F0 & _). cbv zeta in F0.
  unfold AF6a. do 8 (split; [assumption|]). split; [| repeat (split; [assumption|]); assumption].
  unfold StackA.stk_shz0, DEFL_FR6a in *. replace (sp - 336 - (K - 336)) with (sp - K) by lia.
  replace (SP - 0 - (Kc - 0)) with (sp - 336 - Kc) in B9 by lia. replace (Kc - 0) with Kc in B9 by lia.
  replace (sp - 336 - (K - 336)) with (sp - K) in H8 by lia.
  destruct (Z.eq_dec Kc (K - 336)) as [EK|NK].
  - replace (sp - 336 - Kc) with (sp - K) in B9 by lia. rewrite <- EK. exact B9.
  - assert (HZ1 : shz0 s6a_segs m (sp - K) (K - 336 - Kc))
      by (eapply DeflKitA6a.shz0_sub; [exact H8 | lia | lia | lia | lia]).
    assert (HZ1' : shz0 s6a_segs m' (sp - K) (K - 336 - Kc)).
    { eapply shz0_agree; [exact Hag | | exact HZ1]. apply disj_appD.
      - apply DeflKitA6a.nogap_apart_shadow; [exact (zrfo_nogapA Kc X olen' HK0 HKc Ho Ews Ehs Elbs) | lia | lia | lia].
      - eapply fake_disj_shA; [exact HFK | lia | lia | lia | lia]. }
    replace (K - 336) with ((K - 336 - Kc) + Kc) by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | clear - Hs16 HKK16; Z.div_mod_to_equations; lia
                               | replace (sp - K + (K - 336 - Kc)) with (sp - 336 - Kc) by lia;
                                 clear - Hs16 HK16; Z.div_mod_to_equations; lia
                               | lia | exact HZ1'
                               | replace (sp - K + (K - 336 - Kc)) with (sp - 336 - Kc) by lia; exact B9].
Qed.

(** * deflate()'s frame [SP, sp) is not in the callee's write set *)
Lemma frame_keepA : forall L LB Kc m m' X olen',
  FAKEA L LB -> 0 < Kc -> Kc <= K - 336 -> 0 <= olen' <= OLEN0 + AV0 ->
  ds_w_size X = ws -> ds_hash_size X = hs -> ds_lit_bufsize X = lbs ->
  agree_out (ZRFo Kc S SP p zp X olen' ++ FrameA.fake_out L) m m' ->
  forall x : word, SP <= bv_unsigned x < sp -> m' x = m x.
Proof.
  intros L LB Kc m m' X olen' HFK HK0 HKc Ho Ews Ehs Elbs Hag x Hx. apply Hag. intros Hin.
  apply in_franges_appD in Hin as [Hin|Hin].
  - unfold ZRFo in Hin. rewrite Ews, Ehs, Elbs in Hin. cbn [in_franges] in Hin.
    apartF 0%nat 1%nat A01. apartF 0%nat 2%nat A02. apartF 0%nat 3%nat A03. apartF 0%nat 4%nat A04.
    apartF 0%nat 5%nat A05. apartF 0%nat 6%nat A06. apartF 0%nat 7%nat A07.
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFR. unfold DEFL_FR6a in HFR. unfold ds6_SIZE, zsl_SIZE in *.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
      [clear - H Hx | clear - H Hx A01 HFR | clear - H Hx A02 HFR | clear - H Hx A03 HFR | clear - H Hx A04 HFR
      | clear - H Hx A05 HFR | clear - H Hx A06 HFR | clear - H Hx A07 HFR Ho]; lia.
  - pose proof (fake_regsA L LB HFK) as (D0 & _). pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFR.
    unfold DEFL_FR6a in HFR. exact (D0 (bv_unsigned x) ltac:(lia) Hin).
Qed.

(** DeflStgA r2's (f): the re-anchored memory keeps the live blocks of LB outside deflate()'s frame, when the call
    keeps them outside its own non-fake writes: the fake region lies apart from every region DI or the call writes *)
Lemma keep_mfrA : forall L Kc (LB : list ABase.ablock) m1 m m' X olen',
  FAKEA L LB -> DI m1 m X -> 0 < Kc -> Kc <= K - 336 -> 0 <= olen' <= OLEN0 + AV0 ->
  FrameA.fk_keep_out (ZRFo Kc S SP p zp X olen') LB m m' ->
  FrameA.fk_keep_out [(SP, 336)] LB m1 (mfrS L m1 m').
Proof.
  intros L Kc LB m1 m m' X olen' HFK HDI HK0 HKc Ho HKO a Ha HW HLB.
  assert (Ea : bv_unsigned (Z_to_bv 64 a) = a)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
  (* F4: the z_stream's bytes are m1's in mfrS *)
  destruct ((strm <=? a) && (a <? strm + zsl_SIZE))%bool eqn:EI.
  { apply Bool.andb_true_iff in EI. destruct EI as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
    rewrite (mfrS_strm L m1 m' (Z_to_bv 64 a)) by (rewrite Ea; lia). reflexivity. }
  assert (NS : ~ (strm <= a < strm + zsl_SIZE)).
  { intros [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. rewrite E1, E2 in EI. discriminate EI. }
  rewrite (mfrS_out L m1 m' (Z_to_bv 64 a)) by (rewrite Ea; exact NS).
  unfold mfrA. rewrite Ea.
  destruct (in_frbA (FrameA.fake_out L) a) eqn:E; [| reflexivity].
  apply in_frbA_iff in E.
  pose proof HDI as (_ & HR & (Ews & Ehs & Elbs)).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & HagG & _ & _) & (_ & _ & _ & _ & Eout & Hao & _)).
  pose proof (fake_regsA L LB HFK) as (D0 & D1 & D2 & D3 & D4 & D5 & D7 & _).
  assert (FR352 : DEFL_FR6a = 336) by reflexivity.
  rewrite (HKO a Ha); [| | exact HLB].
  - (* m a = m1 a: a lies outside DI's regions *)
    apply HagG. rewrite Ea. intros Hin. unfold DeflKit6a.GDo in Hin. cbn [in_franges] in Hin.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
      [ exact (D0 a ltac:(lia) E) | exact (D1 a H E) | exact (D2 a H E) | exact (D3 a H E) | exact (D4 a H E)
      | exact (D5 a H E) | exact (NS H) | exact (D7 a ltac:(lia) E) ].
  - (* a lies outside the call's non-fake writes *)
    intros Hin. unfold ZRFo in Hin. rewrite Ews, Ehs, Elbs in Hin. cbn [in_franges] in Hin.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
      [ exact (D0 a ltac:(lia) E) | exact (D1 a H E) | exact (D2 a H E) | exact (D3 a H E) | exact (D4 a H E)
      | exact (D5 a H E) | exact (NS H) | exact (D7 a ltac:(lia) E) ].
Qed.

(** r4 W3: the callee's stack window's shadow inside deflate()'s window's *)
Lemma shrng_sub9 : forall RNG0 (a K0 a' K' : Z), rng RNG0 (shadow_of a) (Z.of_nat (nshz a K0)) ->
  0 <= a -> a <= a' -> a' + K' <= a + K0 -> 0 < K' ->
  rng RNG0 (shadow_of a') (Z.of_nat (nshz a' K')).
Proof.
  intros RNG0 a K0 a' K' H H0 H1 H2 H3. eapply rng_sub; [exact H | ..]; unfold shadow_of, nshz;
    rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia);
    Z.div_mod_to_equations; lia.
Qed.

(** * The lz call: the contract at the call, then the re-anchor *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Hypothesis SMALLOC : BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.

(* F4 (unit-d): the z_stream's shadow at the re-anchor mfrS L mem m': mem's when the z_stream lies apart from the fake
   area; when it sits in a live fake frame of LB, its shadow is inside fake_out, the anchor takes m''s there, and m'
   keeps the live frame's shadow (the call's fk_keep_out shadow clause, at the granule start as witness) *)
Lemma ssh_anchorA : forall L LB (W : franges) (m m' : word -> option byte),
  FAKEA L LB -> amem_rng strm zsl_SIZE ->
  (forall y, shadow_of strm <= y < shadow_of strm + Z.of_nat (nshz strm zsl_SIZE) -> ~ in_franges W y) ->
  FrameA.fk_keep_out W LB m m' -> shz0 s6a_segs m strm zsl_SIZE ->
  shz0 s6a_segs mem strm zsl_SIZE -> shz0 s6a_segs (mfrS L mem m') strm zsl_SIZE.
Proof.
  intros L LB W m m' HFK SAM HWS HKO SZm SZmem.
  pose proof HFK as (FA & F8 & FI & _ & FOK).
  unfold DeflBlkApiF6a.fake_okA in FOK. cbn [fst snd] in FOK.
  destruct FOK as [AP|[AP|(c & A & n & Hc & A64 & N64 & AL & AH & S1 & S2)]].
  - eapply (shz0_agree _ (FrameA.fake_out L) mem); [apply mfrS_agree | | exact SZmem].
    eapply fake_disj_shA; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | unfold zsl_SIZE; lia
                          | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | left; exact AP].
  - eapply (shz0_agree _ (FrameA.fake_out L) mem); [apply mfrS_agree | | exact SZmem].
    eapply fake_disj_shA; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | unfold zsl_SIZE; lia
                          | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | right; exact AP].
  - set (sh := shadow_of strm) in *. set (ln := Z.of_nat (nshz strm zsl_SIZE)) in *.
    eapply (shz0_agree _ [(0, sh); (sh + ln, 2 ^ 64 - (sh + ln))] m);
      [| intros y Hy Hin; cbn [in_franges] in Hin; lia | exact SZm].
    intros x Hx. cbn [in_franges] in Hx. pose proof (bv_unsigned_in_range _ x) as R.
    unfold bv_modulus in R. cbn [Z.of_N] in R.
    assert (Hx' : sh <= bv_unsigned x < sh + ln) by lia.
    set (a := bv_unsigned x) in *.
    assert (NE : ln = Z.shiftr (strm + zsl_SIZE - 1) 3 - Z.shiftr strm 3 + 1).
    { subst ln. unfold nshz. rewrite Z2Nat.id; [reflexivity|]. unfold amem_rng in SAM. unfold zsl_SIZE in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    set (a' := 8 * (a - SHB)).
    assert (ARITH : A <= a' < A + n /\ shadow_of a' = a /\ ~ (strm <= a < strm + zsl_SIZE)
                    /\ shadow_of (ABase.al_fake L) <= a < shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8).
    { subst a' sh. rewrite NE in Hx'. clear - Hx' A64 N64 AL AH S1 S2 SAM F8 FA.
      unfold shadow_of, amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ, zsl_SIZE in *.
      rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    destruct ARITH as (W1 & W2 & W3 & W4).
    rewrite (mfrS_out L mem m' x W3).
    rewrite (mfrA_in (FrameA.fake_out L) mem m' x) by (unfold FrameA.fake_out; cbn [in_franges]; right; left; exact W4).
    rewrite <- (zw_u x). change (zw (bv_unsigned x)) with (Z_to_bv 64 a).
    apply (HKO a ltac:(lia) (HWS a Hx')). right. exists a'. split; [| symmetry; exact W2].
    exists c, A, n. split; [exact Hc| exact W1].
Qed.

Lemma call_lzA : forall (entry Kc : Z) (f : deflate_state -> Z -> deflate_state * block_state)
    (SAFE : deflate_state -> Z -> Prop) (ra' : word) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
    (regs : bvmap 5 word) m1 m X,
  DeflBlkApiF6a.lz_contract6aF AHEAPa ROM entry Kc f SAFE ->
  0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 336 -> ret_ok ra' ->
  FAKEA L LB -> DI m1 m X -> AF m -> SAFE X flush ->
  TreesApiF6a.trees_tab_shz m -> DeflPremA.relro_noneA m -> ShadowWrA.stk_shw s6a_segs m SP Kc ->
  AHEAPa L RNG st LB m -> AFake_iface.afake_rng L RNG ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L ->
  DeflBlkApiF6a.lz_apart_fake L LB S p zp ds -> DeflBlkApiF6a.lz_live LB S p zp ds ->
  getr regs 4 = zw RTlsA.RATP_A -> getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw SP ->
  getr regs 1 = ra' ->
  (* lz_contract6aF r4's W1 (r3's (a)): the state's own window at the call *)
  DeflKitA6a.rwin m S dsl_SIZE ->
  (* r4's W2 (the input apart from the fake region, at the call's ds), W3 (deflate()'s stack window's shadow in the
     footprint), W4 (the trees tables left to the image, at the call), W5 (the fake region's geometry) *)
  (INP + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= INP) ->
  rng RNG (shadow_of (sp - K)) (Z.of_nat (nshz (sp - K) K)) ->
  TreesRodA6a.trees_rod_clearA m -> AFake_iface.afake_geom L ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw entry) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ getr R 10 = zw (bs_code (snd (f X flush))) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out ((SP, 336) :: FrameA.fake_out L) m1 (mfrS L m1 m')
    /\ agree_out (FrameA.fake_out L) mem (mfrS L mem m')
    /\ (forall x, mem x <> None -> mfrS L mem m' x <> None)
    /\ DKHA ROM (mfrS L mem m') S p zp ds flush ra sp K FR
    /\ DeflKit6a.DI ROM (mfrS L mem m') S p zp ds sp K FR (mfrS L m1 m') m'
         (fst (f X flush))
    /\ AF m' /\ AHEAPa L RNG st LB m'
    /\ (forall x : word, SP <= bv_unsigned x < sp -> m' x = m x)
    (* r4: the call's item (f), the live blocks kept outside its non-fake writes *)
    /\ FrameA.fk_keep_out (ZRFo Kc S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm (fst (f X flush)))))))
                          LB m m'
    (* DeflStgA r2's (f): so the re-anchored memory keeps the live blocks outside deflate()'s frame *)
    /\ FrameA.fk_keep_out [(SP, 336)] LB m1 (mfrS L m1 m').
Proof.
  ltac2:(KReplay.run1z (kr_t_DflA6a_9 ()) [] "#4OCp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g004=S10Q10g002]S11!s1$1NaS12Q11g02\OS13O2pB1000!s+%Q!sM$p-0!s;/g0000S14g000SS15g0011S16Q!s%1g001VS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g020cg02]jg004[S1?g0229S1@O1g02_4Q!t6$;1S1A!t,$!s}&BO1S1CQ1>O2S1DQ1>g002;Q14Q15Q19!sK%EO1S1F!u3%S1GQ1G!ug%_`p,2fxp,2rcp,6AHEAPap,3ROMf;f:f9f8O8g00lmS1Hg00jWS1If;O2g00EVS1J!va$2aAS1Kf<g00:SS1LQ!uX%MO2Q1IO3g00HgS1Nf=g00ICS1Op,1KQ1L!vM1!uL%!uE$PO1S1QO1!s$'S1RO2O2g02aaf;!v-$3Nf;f9!tW$5;S1S!u'%p,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006LS1Tf8f7f6O<g02baS1U!sY>Q1Tf8O8f@f8p,5flush!tY$d5f:!tY$eS!tb&fmg009?S1Vf<Q1O!sh$Q1RO2S1WfEO4!w$+fBp,3RNGfAf@f=O5g02h?fC!s;%O2Q1Ng00I`S1XQ1Xg02i[S1Y!wk$O1!vV4!s%%<!vL,O1S1ZO1S1[O2p,1KO2!tX$!s~$!s0$g02j`S1\fEO1!uA$l3S1]fFfD!u}5O6g02mSS1^!tN$fE!sI7Q1J!z7$2nmS1_fEg02onS1`Q1C!t}$!{a$ag02KjS1bg030QS1c!sD$aO2dO3!x6$L?S1dg0314O1O3!sz%Q1_fFQ!sp,!y0$eQ1bQ!sf&e!sf$S1fO2Q1dp,1S!sc1G!sc-A!yu&gO1S1h!sk-h!tS&!sh$!xQ&!sl0H!sl-!}1,i!si-i!tV&j!sl$Q1WO1S1k!sj/I!sj-7O1!sb-!s7%!tR&fMO3g032AS1lfHp,1Sg02A_S1mO3g01U\S1nQ1N!y/$0o\S1o!wP$O1g00S<S1p!#57$fFS1qg00D>S1r!wm%!u&$sO2S1tO2S1ug033US1vfNO1!y3$Q1XQ!s5%g034iS1wO2Q!t-+!}8%36BS1x!zh%g037DS1y!{R'!z'%S1z!t[$J=S1{g038VS1|Q1z!sD%O1!uU$9cfK!t5$;D!yn%QO2fEQ!}~LQ1TfNfMfLO<g007cS1}g008>S1~Q1V!|27A!s+1!s//!s5+!s8%!xL%20O1S2!s0$2!|j023!s,%4!s</!s9%5!tG:AQ!sT76!tu=!s/$!t7%!s^57g00;V!v;>O6S28!va1g00<gS29g00=DS2:!y$&!}6$S2;fNfMO;Q!vc$>cS2<!wMNOfNg00@4S2=fM!xh$ANS2>!s2&BfS2?fMO1Q1rfMO1O?Q1}Q!#9/%0F0S2@!sD$2@!zc'3!sG/GJS2A!sG%A!sG-JQ10Q2:!s?%!uC'O3O2!zc&<aS2BQ1DQ1DQ2BQ!#;8%}g03=;S2CQ1V!{$+>CS2Dp,2fxfSQ1df[O1fQg03?DS2EO5Q!sC'1fWf0Q2EO5O4!tp'!~6$1!~6'eQ1bO3S2FO2S2GQ1dg03@WS2Hg03AgS2IQ11Q13fYfP!#9?+S2JO!xV%3!s|9i!s|&KO2Q1kO3S2L!sO$4Q1CO1S2MQ1Jg01F2S2Ng03BDf0g03CKO2g02G=O3S2O!s},3f1O2S2PQ1_fUf1O2O3!#>T$i201rpB1120!xu%``S2Qg017ZS2RQ12Q10Q10O2S2Sg01PTS2T!s9%Q1WQ1RO4S2Ug0296S2VfVO1O3fRg02:JS2WfVfRf0O3S2X!u]%2QQ!sL%!yx%Q2WfV!s1%!sM%Y!v+&>g00d=S2Z!u8$F!sI+1g00dVS2[Q1EO1S2\O3O1S2]Q!sP'Q2WfX!sU&2f1O4Q!sJ%!uc'11x!uc$1!y+%D[S2^!{Z%Q2Y!{W7!wv%p,2ra!{d/!|C$!#4e'!sb:!sU,Q2X!we$F1S2_!x}%Q2JO3S2`O<!sp$!#?pB0O8S2aQ1}!#?3+!{2&fUfTf0O5!vW%!s+$NQ1Wg01aNQ1=f!x&$bO2Q1HQ2b!#>Q%O2S2c!vQ%!vF$1fSf!zK$!#Fm'!vB+FNS2dg027iS2efZp,1SQ1W!ty+fPQ1{g00J]S2f!}s%g_S2gQ1rQ2`!{H$2O1O7fTfQf0O4Q2dQ2RQ2SQ2Ug01;PS2hQ2SO1S2iO3S2jfTfRQ2XO4!~4%!s$7i222m'pB012!s4$31R!s3$3O2f0Q!#8Y$25Q26Q27Q!#5i2Q2;fPfO!x0%!#5HORfQQ2=fPO1Q2>!s,%?!s,$1rfP!#59/Q2@!sF%!#545Q2A!sB%!#5/6P!#5/6!twTSfRQ2=fQ!tw%!s,$?!s,$1rfQ!tw4Q!tw>Q!tw;Q!tw5Q!#6y6Q!#6t,!#6R'WQ1df_O1fUQ!#6j1[!#6j52GQ1dQ2HQ!#6H']fT!#6H-k!#6H-!#5}$2MQ!#5U'!#5L$Y!#5L-!#5G'Q2Q!zL+Q2VfZO1O3fVQ2WfZfV!#4C$l!#4j-Z!#4j-Z!#4j-m!#4j&Q!#4>1\!#4>;!|u+Q!#44+m!#44]!y-BQ2lf0Q!#4/+kO3S2n!#4/$!#3b1Z!#3b%YfX!#3b,!#391W!#397!~?$ef^!#3/3TQ1{Q2f!yW$!~}%n!~}-XfU!~}+jfXfVQ2l!~b?!~\'!~W-!|2PUfTQ2=fS!|2%!s,$?!s,$1rfS!|24T!|2>T!|2;T!|26!s{/U!s{>U!s{;U!s{3!},M[Q1dfcO1fY!},3_!},HafX!},/o!},G]!},H^!},$ZQ2Wf^fZ!|^%p!},/^!},/^!},/q!},;`!},Pq!},^q!},Cp!},0oO3S2r!},8^!},&]f\!},=[!},?b!},4X!},4r!},-\fY!},-\fZQ2p!},R!{6+W!{6>X!{6;X!{64!s]/Y!s];Y!s]1!{kM_Q1dfgO1f]!{k3c!{kHef\!{k/s!{kGa!{kHb!{k$^Q2Wfbf^!{D%t!{k/b!{k/b!{k/u!{k;d!{kPu!{k^u!{kCt!{k0sO3S2v!{k8b!{k&af`!{k=_!{k?f!{k4\!{k4v!{k-`f]!{k-`f^Q2t!{kYAf[!zp;\!zp1f9!#:NP_f^Q2=f]!#:N$!s,$?!s,$1rf]!#:N%g00P3S2wQ1Vf_g00Q6S2xp,1p!#au%7O1g00R>S2yg00R]S2zO1Q1p!tp$=f^!#aM$0TNS2{!s:/O7!vz$!s~+U`S2|!s~'iQ2y!s%$z!#WM$}!sw'>!sc%Q!sr&>!sr9VfS2~!sr-!se+?!se1?!se-g00WlS30!sj'Y7S31!sj%!v\&1SQ1r!sX$6!sV%Z=S32!sV$!sH$!sD'4!sD%[FS33!sA23!sA%\bS34!wnN`f_!sh'<g00^7S35!sL$!vl&!v#&!uG&!sQ'5!yu/!#4{LdQ1dflO1fb!#4{2h!#4{Gjfa!#4{,36!#4{Ff!#4{Gg!{J$cQ2Wfgfcf0O3S37!#4{-g!#4{-g!#4{,38!#4{:i!#4{N38!#4{\!sb9!#4{,37!#4{-36O3S39!#4{7g!#4{%ffe!#4{<d!#4{>k!#4{3a!#4{239!#4{,efb!#4{,efcQ37!#GoR!}T$aQ!#3C2!~E'!#39+`!}Y/!s5&!~@/bQ!#3//!~z-a!~z1a!s`6!~u:!s`0?!s`/!~p%bQ!~k8a!~k&Q!~f%b!~K+a!~f&Q33!s<2!zF$!~\Pcfb!sc'<Q!~W-a!~W%!s,$!u%$!sL'!~W1!ut+c!vV<b!vV1b!vV3c!vV<!s`0?!s`/!vV%c!vV9b!vV1c!v@+b!vV-!s<1!vVUdfc!sc'!vV0b!vV%!s,$!u%$!sL'!vV-!#6,LhQ1dfpO1ff!#6,2l!#6,Gnfe!#6,-:!#6,Fj!#6,GkO1O3fgQ2Wfkfg!#5^$;!#6,-k!#6,-k!#6,-<!#6,:m!#6,O<!#6,]<!#6,B;!#6,/:O3S3=!#6,7k!#6,%jfi!#6,<h!#6,>o!#6,3e!#6,3=!#6,,iff!#6,,ifgQ3;!#6,We!}i<d!}i1d!}i3f!}i<e!}i1e!}i3f!}i9e!}i1f!}S+e!}i-!s<1!}iUgff!sc'!}i0e!}i%!s,$!u%$!sL'!}i/!ur+g!ur<f!ur1f!ur3g!ur9f!ur1g!u\+f!ur-!s<1!urUhfg!sc'!ur0f!ur%!s,$!u%$!sL'!ur+!#4[LlQ1dftO1fj!#4[2p!#4[Grfi!#4[->!#4[Fn!#4[GoO1O3fkQ2Wfofk!#44$?!#4[-o!#4[-o!#4[-@!#4[:q!#4[O@!#4[]@!#4[B?!#4[/>O3S3A!#4[7o!#4[%nfm!#4[<l!#4[>s!#4[3i!#4[3A!#4[,mfj!#4[,mfkQ3?!#4[Wi!},<h!},1h!},3j!},9i!},1j!|o+i!},-!s<1!},Ukfj!sc'!},0i!},%!s,$?!s,$!sL&!},,!u6+k!u69j!u61k!tx+j!u6-!s<1!u6Ulfk!sc'!u60j!u6%!s,$?!s,$!sL&!u6&!#3;LpQ1dfxO1fn!#3;2t!#3;Gvfm!#3;-B!#3;Fr!#3;G!#XC$oQ2Wfsfo!~l%C!#3;-s!#3;-s!#3;-D!#3;:u!#3;OD!#3;]D!#3;BC!#3;/BO3S3E!#3;7s!#3;%rfq!#3;<p!#3;>w!#3;3m!#3;3E!#3;,qfn!#3;,qfoQ3C!#3;Q!|I%m!|I9l!|I1n!|3+m!|I-!s<1!|IUofn!sc'!|I0m!|I%!s,$?!s,$!sL&5!~W-!tf$o!tP+n!tf-!s<1!tfUpfo!sc'!tf0n!tf%!s,$?!s,$!sL&5!~/QtQ1df|O1fr!~/3x!~/Hzfq!~//F!~/Gv!~/Hw!~/$sQ2Wfwfs!}`%G!~//w!~//w!~//H!~/;y!~/PH!~/^H!~/CG!~/0FO3S3I!~/8w!~/&vfu!~/=t!~/?{!~/4q!~/4I!~/-ufr!~/-ufsQ3G!~/S!{y$q!{c+p!{y-r!s<+q!{yXsfr!sc'!{y0q!{y%!s,$?!s,$!sL&5!}_+3fs!tK+r!tKXtfs!sc'!tK0r!tK%!s,$?!s,$!sL&5!}DOxQ1dp+01AO1fv!}G3|!}GH~fu!}G/J!}GGz!}GH{!}G$wQ2Wf{fw!|x%K!}G/{!}G/{!}G/L!}G;}!}GPL!}G^L!}GCK!}G0JO3S3M!}G8{!}G&zfy!}G=x!}G>p+01@!}J4u!}J4M!}J-yfv!}J-yfwQ3K!}JS3fu!{d+t!{dXwfvQ1rfu!{d3u!{d%!s,$?!s,$!sL&5!}/&!t3OxfwQ1rfv!t33v!t3%!s,$?!s,$!sL&5!|oM|!|o&EO1fz!|o2!}/$!|rGp+01Cfy!|u/N!|uG~!|uG!y3$!|x${Q2W!s4$f{!|T%O!|{-!sM&!|~+!yj&!}%,P!}%:p+01B!}+PP!}+^P!}+CO!}+0NO3S3Q!}+7!uV'RNGf~f}!}/=|!}/BD!}/4y!}/4Q!}/-}fz!}/-}f{Q3O!}/S!{dOzfyQ1rfx!{d3y!{d%!s,$?!s,$1rfy!{d$!zh&0!#pE+z!#Sk$9Q1i!$/X,2S3R!y+&!sU/>!sU'!$0%6!#Tf'!sJ&A!sJ2g00e8S3SQ1qQ1r!sL$1Q1s!si0!$2@2!sL%O2O1S3Tg00i:S3U!s>+S3VO2!s[5!tF'!u=$WO1S3XQ!s\$!s?+S3YO2S3Z!tJ&NQ1IQ!sr%NQ3XQ3T!wm/!#39K!~t$!#3<%IO1f~!#3<5E!#3<JGf}!#3<-[!#3<E!#3s$!#3?ID!{a$+01@!~H&D!#3G$!~p$\!#3E1D!#3E1D!#3E-]!#3E=F!#3EO]!#3E]]!#3EB\!#3E/[O3S3^!#3E:D!xG%!vo$p+01B!#3K;!xb$!#3NAH!#3N3}!#3N3^!#3N+!t?%~!#3Q+!s7$!wq%3\!$2'W!~L+|!}Q$!~::}!~:F}!~:9Q!~5+}!~5H}!~5,_!}R%!s9%S3`O2Q!}O2`!}O,_!ue/!u96~!u9F~!u9C~!u9H~!u9,a!u9&!s9$S3b!u95b!u9,a!u7-!#3`NE!#3`%M!z3%C!#3c5I!#3cJK!yi%!#3f,c!#3fIG!#3fJH!#3f&D!~i&H!s3$!#39$d!#3f1H!#3f1H!#3f-e!#3f=J!#3fOe!#3f]e!#3fBd!#3f/cO3S3f!#3f:H!#3f+!s'$F!#3f?E!#3fAL!#3f2!xL$!#3i3f!#3i0Fp+01C!#3l0!s:$DQ3d!#3l^>p!#QM$!}?C!tt$!}BB!sJ'!}ED!sO+!}H%g!#>/%!s<'S3h!}K5h!}K,g!}K-!tw8C!twFC!twKC!tw,i!tw,!s<$S3j!tw5j!tw,iO!#3BVI!#3B%Q!yg%G!#3B5M!#3BJO!y?%!#3B,k!#3BIK!#3BJL!#3B&H!~E&L!s3$!~m%l!#3B1L!#3B1L!#3B-m!#3B=N!#3BOm!#3B]!#I?AQ3!$]c/3kO3S3n!#3B:L!#3B+Kp+01J!#3B?I!#3BAP!#3B6F!#3B3n!#3B0Jp+01G!#3B0!s:$HQ3l!#3B^!|z$E!|zFF!|zKF!|z,o!|z,!s<$S3p!|z5p!|z,oO!~q1!tN/G!tNKG!tN,q!tN,!s<$S3r!tN5r!tN,qO!~HUM!~H&U!xm%K!~H6Q!~HKS!xE%!~H-s!~HJO!~HKP!~H'L!}K&P!s3$!}s%t!~H2P!~H2P!~H/u!~H>R!~HP!$V9]3!$V9B3!$V9/3sO3S3v!~H;P!~H,Op+01N!~H@M!~HBT!~H7J!~H4v!~H1Np+01K!~H1!s:$LQ3!$VWU!|Q/I!|QKJ!|Q,w!|Q,!s<$S3x!|Q5x!|Q,w!}w0!t/;K!t/,y!t/,!s<$S3z!t/5z!t/,y!}XTQ!}X&Y!w}%O!}X6U!}XK!#:f&!}X,{!}XJS!}XKT!}X'P!|[&T!s3$!}'%|!}X2T!}X2T!}X/}!}X>V!}XP}!}X^}!}XC|!}X0{O3S3~!}X;T!}X,Sp+01R!}X@Q!}XBX!}X7N!}X4~!}X1Rp+01O!}X1!s:$PQ3|!#<zX!|27!#mx'!|/,!s9&!|+3!sE'N!sE&!|8%!sx5N!u>+!}X'!sf1O!sfBO!sf,!}7PU!}7&]!w\%S!}76Y!}7K[!w4%!}7,40!}7JW!}7KX!}7'T!|:&X!s3$!|b$41!}72X!}72X!}7-42!}7>Z!}7O42!}7]!sb9!}7-41!}7/4!u0$3!}7;X!}7,!#3N$!}7@U!}7B\!}77R!}7343!}71!w?$S!}71!#5d$Q41!}7S!{i1Q!{iBR!{i,g00k5p!#mSA!wi:p,2HH!w%%!}=$p,1K!sF$O!%MG,0lPS44Q1i!%Jg&!s%/!%D_$45O1S46O1S47O1S48O1S49O2S4:O2S4;O2S4!t4,Q1Ip,1SO2S4=!s5$!#5V%!%Rs7!s++gO1S4>!un$!s$12Q4:!#3P'}Q1HQ1I!$a,'O!%IS&!$a>'3RO2S4?!s[2!wE$!$R[&O2S4@!s^'|!s^0A!s^8~!s^,B!s^'!$Er&!#pp%!#LC'2S4CO2S4D!sp6g00mIS4E!su,F!su&!s:'Q2!vk$G!tU7!$:x&O2S4H!s^&!s:'!v|3!wx%IO1S4!#BD$1S4KO2S4L!te9nVS4M!yh$!t-%N!tf'!s;'Q3ZO2S4O!se/!td$!%M[,!wb$u!sH&!s$1S4P!s[%4<Q4P!#7}OZ!#7}%b!~J%X!#7}5^!#7}J`!#3W$!#7},Q!#7}I\!#7}J]!#7}&Y!#7$%]!s3$!#7P$R!#7}1]!#7}1]!#7}-S!#7}=_!#7}OS!#7}]S!#7}BR!#7}/QO3S4T!#7}:]!#7}+\p+01[!#7}?Z!#7}Aa!#7}6W!#7}3T!#7}0[p+01X!#7}0!s:$YQ4R!#7}Q!{4$g03G!t^$Z!sl$p!#=a&!yN$bp+01Qp!#R`&Sp!#9;&Up+0!w4'!wp'!sf%!w60!#;R$!wr&+01_Q!#;W$bQ1IO;g03IFS4U!vu,b!v27XO7!}4%!t7/Z!t74Y!t7/`!t7&c!t7$Q!t2/c!t27YO7!~5P_!~5&g!xZ%]!~56c!~5K!#={&!~5,V!~5Ja!~5Kb!~5'^!}8&!xG$!%/%$4W!~52b!~52!%//-4X!~5>!%/2O4X!~5^X!~5CW!~50VO3S4Y!~5;b!y2,!s6$`!~5@_!~5Bf!yu7!%/D34Y!~51`p+01]!~51!s:$^Q4W!$\oR!|5-\!|54[!|5/b!|5&e!|55!u>9O7g01YaS4Z!uB$!#pW&Q10!%QB$JYS4[!z9$SQ!%d=&!wO$0Q10!yX%\!{c$!s6,]O2Q1v!tT$!#AH,!s8+Q1wO2S4^Q4\!uf+0S4_!{I'!%X;%!t|%mO4S4`!sA2!#B<+29Q1if0O2S4aO4S4b!sP4!#B-&!sF%c!sF4!#An3+01!%/]$4!sR3!#AK+9Q2:!sO&Q1a!sR8!#@7'!#RD7!$&e'!#HR+!s9'4Q2iO3S4dO3S4eO3!s$'g03K!tC$!#?d$!t9,!#BR&g01XYS4fO4S4gO3S4hO2i241z!w$$4Q!xP&A!xP0Q!xK%!wD+!w2>3RO4S4i!w$<!sF%j!w$<!wH%kQ!uK/Q4h!xp&!tn+:!tnI!tW+!t@?CO4S4l!x6>f0!x-&S4mQ4d!tg,!ti73Z!tbT!tK?;O4S4n!yO<!#3A$!xy$o!tf:p+01L!yw9]!yw5!s9&f?O6!z}&]O1foO6!{\&]O1fpO6Q2@!s4'tO6Q!#D^$cp!#@n&!#3D/]O6S4peQ4p!v5,!#3-%J!uC$]Q1IO3S4qQ2BQ1@!s%$}g03LOS4rQ1@f0!{8$!#Zv&g03LfS4sf0O1!#3k+1O3S4t!#3O'4t!#3v+!%F=%XQ!sZ%g03N:S4uf0!us$2O2S4vO2i251b!vQ$5!#3x+g03ONS4w!#9o4O4S4xO3Q1@Q!ts-c!}9$Plp,2rcQ4sf1!~;%!s0&4uf!w8%3S4y!#9B,5Q!%wv%p!#@8&!v`0_O6!x4%!v[/!vM1!tS/fO3S4zQ4v!u<&!uF-Q!u&+zQ!tP1g0127S4{!t2JhO3!t/:w!u54bO4O3S4|!vJ2gO3!tR2Q!#9V5!t]Ii!t]:S4}!}64!#8M&!#86Ic!#86Jc!#8624g!}n<!}F9c!}3%S4~O1S50!}L,c!#8E/O3S51O3S52!~O,!#7e<!#46%}!#46EkQ!sy=:!syY!#51&4mQ51!#4P-!#635!s}Wn!w2,!#5X0!t0'f!w2:b!w2&53O1S54!w2,!s?&fD!#5X'b!#5<%!x~%bO1fu!#5X'bO1fyO6Q4|ef0O4i263LBA!tI$6i273HLV!s3$7f1f0O2n21010!s#$12!s/&!~Z/b!|K4^O6Q4ZQ3SQ1s!s+$!#B=&!#Wj'!$$=$f0O2!#B1'f!#B13f!#B1%!%~~0i281a!tn$8p!$&I$!#uf&_O1O1S55fEO6!tB<Q55!tC-!#CN'4^!&$43R=p!&/U&N!&/X9!s%VA!s%:!sA>AQ48!#\J$!s$/S56!s;5!s$SS57Q!&25'O2S58g03SE!#PT%!&&O$Q1O!#HJ%kO2S59!s0$p+01Gg03TfS5:!vF+}Q58!vL$!&30A!s%V!v;=56O1S5;!ucE!s$B2S5<O2S5=g013lS5>Q!|v%?!#_g%54O2S5@Q5>Q3WO1S5A!#af&XO2S5Bg014QS5CQ1iQ49O2S5D!#ds%1iO2S5E!sU&49!#`P%IQ4:O!&>$%S5!&;a&5G!#a#&!s\$Hg0159S5Ig015US5J!t,%f1O3pB0000i292H!{w%9S5KQ5HQ5I!t9'!t-+pB1!sF$Lg03V3S5Mp+020Q1MO2S5!#bc$I!s9$!}:&I!sA&O!s4'Kp+022!s<$O!&@+/S5Pf2g0169S5Qg016SS5Rg0179S5S!u>'O2Q5EeO1S5TQ5Fp-0!#:\&hg018:S5UO1Q1?Q5UO1g01<0S5V!&AQ$<NS5WQ10f2O2S5Xf1g01L`S5YQ10O1O4S5Zg01<lS5[!s8$g01=JS5\g01=nS5]!s;'>YS5^g01?8S5_Q5_g01?XS5`g01RCS5aQ!sQ&Q5^Q!sG$Q!sB$@8S5b!sB;\S5c!tt%BQS5d!uJ$!&7A%2S5eg01D7S5fQ!sA&7O2S5gO4g01C4S5hO7g01RgS5i!t/7f4O6O7Q2[Q5_O1Q!tT9Q!tO'AGS5j!t4$IO2S5kQ5fg01CTS5lQ10Q5gQ5eO3S5mO4Q5hO7O8g01D^!sz,`O2S5ng01E@f0f2Q5QQ2Ng01FRS5oO2Q1J!s6%G2f!wR$Q5oO3dg01G^!tE%f1O3O4S5pi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!{$$=i2>4__x!#AA$>i2?4__p!sB%?!yM,1}Q1N!#:<$!tZ$!zb&Of1!y=%q!{]0=!s+$>!s+$?f0Q4;!#qV'fBO4i2@7__arith!t`$@i2A7__sat19!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$C!sN'D5cstr0!s5$Di2E4cstr!s4$Ei2F1H!s1$FQ!#61+5=Q5?Q5@Q5AQ5BQ5DQ5GQ5KQ5LQ5NQ5PQ!|?$!um'0Q2hQ!|:/Q!|5$Q5Xf1Q!|5%3O2S5rO4S5sQ!{y&Q5\!yR9!yi>!zr'A!{5+tQ5fQ!yd&eQ!z'&RO2S5uO3!yl&!zlHQ5m!sq-!z]+uO3S5vQ5t!st+O8Q5nQ5!yM%:!yS%!yJ%!yB%!y:'G4__x!#Aq$G!vH,1Nf2!y%$!tt&w!y>%5qQ1OQ5wf3!#4w/!y<1Gf0p+023!y>+!#>j$4!y6%!x[%!xx%!xm/!xd%!x\%!xWu!x=-!~iAH=S5x!vz-v!~Y$!s'&fQ!sB0g!w6$!w;/!w9G!w15Q1XQ1OQ1Of!y'%f1!s&%!s>%!#38$f!#a<%!w26,!#9U$3!#{z$3!w,~!w,,!w#4!|M$1O2!|Eakg01AjS5yQ5g!vq&S5z!|#,z!{<C!vo$HQ1If0!#>f&f1!zh1!z\'+01gO2!vLSO:Q!&Gd&Q1yQ59O1Q1{Q1|Q!#Cb%O2!#kJ&a!#e;+h!t<$p+01fp!#UG7b!#f+-i!#f+&p,7SMALLOCp,4FRELf6f5p!#qu/!$9v%!#qa'p+01O!xA2>Q!#Pn${!#Bj&0O2S5|!xT7Mp+021!#@M%}!#@h+!xH$!#@]03!#@]7~!}A310Q2RQ5Ug018fS60g019RS6!&ZZ%:;S62!sJ$yQ2}O1S63O2S64Q!sG$Q!sB&}O2S65!s4'zO2S66O3O3S67g01:dS68O2!zR'O3!#8-7!s1%!ze$4O2S69f3Q!#A>'O4!zvax!s+-g!#8,&[O2S6:O3S6;!#8_&BO2S6<!#3Q%t!#8F3!tIWe!#8]+6<!#8W$6=!t$hkQ5yQ5e!#:<P!uz$6;!#6/+!#6%$t!th&>!#:<'O8!#:@H!#6,$i2H4__x4!s4$HQ!yt/!#6>%Xf!w9%f3!#@e'!#:a$4Q!&\k$!~l&3!#S-+Xf3!sY%4O!sP$5!#;3$6?!{;1!#;,:!s+$H!#7#%!#;-%24!#N}+p!#}I&!~R$hO7!#3rR!}}2{Q!}j9}Q!}+2!#7C3Z!{Dag!x7$!xwRv!s[0!xZI!x@+f!#9B$1NQ5wf!#?P7f0Q1\!#N2$1!#?K'Z!#;DTf4f3p+01Jf2!#b7$!$iH$p!$P7&Mp!$`O&KOU!#~yOg!#~y%o!xx%e!#~y5k!#~y-g024jS6@!yg$!#8l+!#z}'p+01mp!#|m$!$#%'6AO3S6B!#zf%U!#9N3d!#9A%n!#;Y$8Q!$$1'!&QY$!&_\$!$$8-Q6A!$#|-!sS/jO!&Qx$Q!$$6:i!$$6:g027LS6CQ2S!#|,%n!#ym6d!#|,26!$j3'O7S6D!$$G%j!#<P&ef0!t\$g00_IS6Ef0O1Q1}!#{]$!s3&!to$!$$N%p+01f!#m\$\O3O1!s?+!#~5$!s<&S6F!u8-1!wa%6@S6!y1$dQ6BO2!$#B2j!#>&+ip+01hf0O5Q2dQ6Dp!#>>&ef0!#}x<!{g$!#}v,!z%Ph!z%%!{r$+01f!z%6!%pf0!y|An!t|$!y|/HO3S6I!y|<e!y|&o!y|4!$//3Q6H!$-sI!%qf<!y^/o!y^7!%n#36!%I+,S6J!y^&k!y^'f!y^&Q!yYIg!yY/!yC4Q!y>%eQ6I!y>5k!y>,jp!|@$!y>'Jp!yR'f!y>M!y<Pi!y<&!$-_%g!y<6m!$4:Jo!tw$!y9/K!xEJk!$4:Jl!wd'h!$3=%lp!|g&3S6L!$4:1l!$4:1l!$4:,6M!$4:=n!$4:N6Mp!$4:[!sb9!$4:,6L!$4:-6KO3S6N!$4::l!y^,kp!|;$!$4:>i!$4:@20!|S7f!|S4!$XA+7p!{#'g!$4:0!s'$hQ6L!$PHR!{$Hj!{$&2!uM%h!{$6n!#5>L2!#z3$!{'/OO3S6P!#5>;g!#5>$21!#5>FO!{wJl!#5>F21!wi7g!wi4P!#5>-!|''m!|X+!#5>Pi!#5>FgQ6P!#5>4m!z^,!}m$k!#5>'Qp!zr'h!#5>F!y,Gk!y,&3!{T&!y,12p+01o!y,N!yr%!y,/RO3S6S!y,<h!y,&2!#BC62Q2F!#BC5R!#BC72Q!&m='!yF31_f4!#G;$!yL$m!yLH2!yL7h!yL4S!yL/T!yL&n!yL'i!yLQj!yLGhQ6S!yL5n!yL,mp!#@C$!yL&Tp!y`'i!yLE!#;\Om!yS&5!yS%k!y=$S6U!#3]/21!#;_I!#\F$j!yS/!$Hs%S6W!~iDof1O2S6X!#;eE20!we'l!#:h$!#4|$l!#;8$Y!#;e0!#M;$!#;e+20!#;e-Z!#;e<22!#;eOZ!#;e]Z!#;eBY!#;e/VO3S6[!#;e9!uV$!y_&o!yo$f0O5S6\Q!#;h:m!#;hA4!|W7j!|W4[!|W/]p!#Gr&kf0O4S6^!#;n+!s=$lQ6Y!#;nR!{14!zh-4!zh5!#5@46[!#4v;j!#4v%4!#4v64!#4v$!{+'!s>/!#4a=6f1O2Q!{8:!#4X$6]!{83k!#3wPl!#3wFjQ6[O2!s6$\Q6^!w9;Q!#3/<n!#3/%6!yH%l!#9\05!|<$f1!wB11!#9\<4!u`$!#3/-_O3S6`!wd<k!wd&5!#iJ$!wd15!#9\8_!#9\75!wy@7!#9\+20!#9\G5!|'7k!|'4!&y:,S6a!xc&1!#4u'f1!xc+1!xc/1!xc8m!#Tu73!#Tu,!xv9kQ6`!#9o321!#36'!#6E$of1!#9o%ap!#3J&lf!$ou;!#9gN21!y^&9!y^%o!#FC425!#9dJ7!zW$!y[/b!#9d&c!#9dB2!'+y$6d!#9dF4!wm&20!#8g%4!y5%0O3S6e!#9d14!#9d14!#9d-f!#9d=6!#9dOf!#9d]f!#9dBe!#9d/bO3S6g!#9d:4!yT,!vB$2!#NK>21!#9aA8!|\7n!|\4g!|\/h!tE$!zx%!#NN-!s:$20Q6e!$[bR!zz90!zz&8!zz%!&4J17!v'$f3!#5Z04!#9v1g!#58;n!#58%8Q1If4!#5818!#9v%c!#4{18!#4{?:!#9v$d!#9v>h!{J21of4!#49'4!#49-4!#496!{l$!#4946!#49CnQ6g!#494!yc54!#49%!xS/4!#49;!w;%5!#9o<8!#5$$!#3:,iO3S6j!w]<o!w]&9Q1If5!w]29!#9o8i!#9o79!wr@;!#9o,4!#9oG9!|97o!|94j!|9/k!x\&5!#5$'f5!x\+5!x\/5!x\81!x\87!x\DoQ6j!x\55!x\,4!xa$f5!x\&k!xp+0f5!x\9!#9mO5!}q&=!#44$3!#9m59!#9mJ;p!#J9$!yY,l!#9m&m!#9mC7!#9m$n!#9mF8!wk'4!#8p%8!s3$!#9@$o!#9m18!#9m18!#9m-p!#9m=:!#9mOp!#9m]p!#9mBo!#9m/lO3S6q!#9m:8!yR,7p+026!#9m?5!#9mA<!|Z622!|Z4q!|Z/r!tE$p!zv$!#9m/!s:$4Q6o!#9mQ6@f7!#4h<:p!#C1$!z5'O3!#4b:22!#4b%<Q1If8!#4b1<!#9A%m!#4M1<!#4M?>!#9A$n!#9A>r!zv33f8!#3c'8!#3c-8!#3c74!#3c7:!#3cB22Q6q!#3c4!y758!#3c%!x#/8!#3c9!vw93!vw&=Q1If9!vw2=!#8[6!wM$!sa$!#37-s!#8o7=!wH@?!#8o,8!#8oG=!{;73!{;3!}#,sO3S6t!{I/u!x@&9!#48'f9!x@+9!x@/9!x@85!x@8;!x@D3Q6t!x@59!x@,8p+027f9!x@&up!xT'4f9!x@7!#8{O9!#8{%A!#3B$7!#8{5=!#8{J?p!#IP$!xj,v!#8{&w!#8{C;!#8{$x!#8{F<!wi'8!#7~%!z4$8!#8N$y!#8{1<!#8{1<!#8{-z!#8{=>!#8{Oz!#8{]z!#8{By!#8{/vO3S6{!#8{:<!yP,;p+02:!#8{?9!#8{A@!|f76!#8{3{!|X/|p!#7i&7!#8{0!s:$8Q6y!#^JR!#4L45!#4L%?Q1If;!#4L1@!#8E%w!#3{1@!#3{?B!#8E$x!#8E>|!z@37f<!#3''<!#3'-<!#3'78!#3'7>!#3'C6Q6{!#3'4!xY5<!#3'%!wI/<!#3'7!v6/A!#7t:@!sh$!~0/}!#7t7A!vw@C!#7t,<!#7tGA!z477!#7t<}O3S6!%V-,S70!wo&=!#31'f=!wo+=!wo/=!wo89!wo8?!woD7Q6~!wo5=!wo,<!wt$f=!wo%70!x'+8f=!wo5!#7rO=!#7r%E!~9%;!#7r5!&BkJ2Cp!#GU$!xh+71O!#{+G2?f1O2S7!$+$F2@!wd'<!#6r%!z/$<f0O3S73!#7o1!&Bz12!&Bz-74!#7o=!&BzO74!#7o\!sb9!#7o,73!#7o-71O3S75!#7o:@!yK,?p+02>!#7o?=!#7oAD!|a7:!|a375!|S/6!tE$p!zo$!#7o/!s:$<Q73!#7oR!~q+!#3x:Bp!#A3$!#Ip,!#3u4D!#3u?Ff1O2Q7!#3l>76!z?3;f@!~}+@!~}/@!~}8<!~}8B!~}D:Q75!~}5!xX5@!~}&!wH/@!~}6!v4/E!v4@G!#7',@!#7'GE!yH7;!#7':p!yz$+02;!x'/S77!yg/8!w=&A!~V+fA!w=+A!w=/A!w=8=!w=8C!w=D;Q77!w=5A!w=,@!wB$fA!w=&8!wQ+<fA!w=3!#7:O!&Ff%2I!}\%?!#7:5!&FiJ2!tx$>!#7:-9!#7:IC!#7:$:!#7:F!&Fo&2!&Fo%!xD%!&Fo$7;!#7:1!&Fo12!&Fo-7<!#7:=!&FoO7!'4X]7!'4XB7!'4X/79O3S7=!#7::!&Fo+!#;h$!&Fo?2!&FoA2H!|p7>!#7:3!'4j,S7!~k$Bp!zm$!#7:/!s:$@Q7;!#7:ZG!#3F?J!#6T$:!#6T>>!yY3?fD!~=+D!~=/D!~=8@!~=8F!~=D>Q7=!~=5!wr5D!~=&!vb/D!~=4!ur5K!#6:,D!#6:GI!xH7?!#6:>H!sH$!#6:0?!xg/@!v{&E!}V+fE!v{+E!v{/E!v{8A!v{8G!v{D?Q7?!v{5E!v{,!~~$CfE!v{&@!w7+@fE!v{1!#68O!&I>%2!&I>$2!&I>52!&I>J2Kp!#D5$!#68+A!#68I!&I>J2!&I>&2!&I>%!x?%!&I>$7B!#651!&I>12!&I>-7C!#65=!&I>O7C!#65]C!#65BB!#65/AO3S7D!#65:!&I>+!#:c$!&I>?2!&I>A2!&I>62!&I>37D!|L/E!tE$p!zh$!#65/!s:$DQ7B!#{~R!#3%0M!#3%,F!#3%A7E!yJ3CfH!~%+H!~%/H!~%8D!~%8J!~%DBQ7D!~%5!wc5H!~%&!vS/H!~%2!#5J4M!w]7C!#5J>L!sH$!#5J0F!w|/G!vG&I!|k+fI!vG+I!vG/I!vG8E!vG8K!vGDCQ7F!vG5I!vG,!~;$GfI!vG&!v[,DfI!vG/!#5HO!&KD%2!&KD$2!&KD52!&KDJ2Op!#BC$!#5H+!$_4I2!&KDJ2!&KD&2!&KD%!x=%!&KD$7I!#5H1!&KD12!&KD-7J!#5H=!&KDO7J!#5H]J!#5HBI!#5H/HO3S7K!#5H:!&KD+!#9s$!&KD?2!&KDA2!&KD62!&KD37K!|J/!wT$Jp!zf$!#5H/!s:$HQ7I!#5HR!~M1O!tb7E!~M?N!sH$!#U23!t~$!y=&K!yj'FfK!~G+L!~G/L!~G8H!~G8N!~GDFQ7K!~G5!x'5L!~G&!vs/!$]P/!ty&M!ty/M!ty8I!ty8O!tyDG!vj0P!s9$!#690M!u@5M!u@,!u1$KfM!u@%!x2%Q!x27G!yn4!'%l,!v2+HfM!uv,!#5=O!&N9%2!&N9$2!&N952!&N9J2Sp!#AK$!#5=+N!#5=I!&N9J2!&N9&2!&N9%!wA%!&N9$7!&~~12!&N912!&N9-7!&~~=2!&N9O7!&~~]7!&~~B7!&~~/7NO3S7!&~~:2!&N9+!#9h$!&N9?2!&N9A2!&N962!&N937!'#2,S7Rp!#3`&!&N<0!s:%LQ7!'#AR6EfO!}|/P!}|8L!}|8R!}|DJQ7Q!}]5!ve5P!#3w%!uU/P!}#-!tm+Q!tm8M!tm8S!tmDK!#3k/T!s9$!#3k0!$_s42Q!u4,!|&$OfQ!#3k-U!xD7K!xD4S!#3k0!u~$LfQ!uj'!#3iO!&PJ%2!&PJ$2!&PJ52!&PJJ!#?l'!#3i+T!#3iI!&PJJ2!&PJ&2!&PJ%!w?%!&PJ$7U!#3i1!&PJ12!&PJ-7V!#3i=V!#3iOV!#3i]V!#3iBU!#3i/TO3S7W!#3i:!&PJ+!#8<$!&PJ?2!&PJA2!&PJ62!&PJ37W!#3i-X!tE$p!{@$!#3i/!s:$PQ7U!#3iP!}p&S!}p8P!}p8V!}pDNQ7W!}Q5!v[5T!#3_%!uK/T!|s+!t^5Q!t^8W!t^DO!#3P/!t<$O!#3P0Y!t}5!&+\+!{i%SfU!#3P-Y!x'7O!x'4!&/00!uo%Pf!wk&!#3NO!&Ra%2!&Ra$2!&Ra52!&RaJ2[p!#=}$!#3N+Z!#3NI!&RaJ2!&Ra&2!&Ra%!w=%!&Ra$7[!#3N1!&Ra12!&Ra-7\!#3N=!&RaO7\!#3N]\!#3NB[!#3N/ZO3S7]!#3N:!&Ra+!#5e%!#3N?!&RaA2!&Ra62!&Ra37]!#3N-^!tE$p!{>$!#3N/!#7~$Q7[!#l%R!}a1S!}a8Y!}aDRQ7]!}B5!vN5X!#3A%!u>/!+_[%!ss,S!~V0\!s9$!~V1_!t:5Y!t:,!zq$WfY!~V/]!w37S!w34_!~V1!#;d$fYO4!~TRY!~T&a!xy%W!~T6]!~TK!}w$V!~T/`!~TJ[!~TK\!~T'X!}W&!w;$X!~#%a!~T2\!~T2\!~T/b!~T>^!~TPb!~T^b!~TCa!~T0`O3S7c!~T;\!yp,[p+02Z!~T@Y!~TB`!zG7V!zG4c!~T/!ya$Zp!{<$!~T0!s:$XQ7a!#KgR!uD$U!|v0!}I$U!#YQ/2!v%E\!~/&!tq/\!|=$!sa2!&Pv+!ys%[f]!}V/!&PG62W!#[Q>`!sH$!#[Q8!to+Xf]O4!}pP]!}p&e!x=%[!}p6a!}pKc!v3%!}p-e!}pJ_!}pK`!}p'\!|s&!v5$\!}C%f!}p2`!}p2`!}p/g!}p>b!}pPg!}p^g!}pCf!}p0eO3S7h!}p;`!z2,!vt$^!}p@]!}pBd!za7Z!}p4h!}p/ip!|h'[!}p1!s:$\Q7f!#InR!uU-_!uU,!su$]f_!}D&!tE/`O4f5!~P&[!|P0!{N$[!~P4!v6$0Q2@!sS0!#@A&!#<u-jO1!&3/$!#97$!sb-AQ!sC%A!sC7:!sC&:!sC6!'Lm&!sI$O!'X<,!sQ&2!sS6>!sS+@!sx=?!sK+A!sK;g02BgS7k!tJ-!tr+!&;B$!sX'!'&:&!sP$S7lO1!&3b'!t$$!t&1!&7G07l!y5%S7mQ3U!s5$S7nO!'Xk6!st+!sU$!'5j+!s<+!t4%NQ1IQ!si%NQ7oQ7m!yc7!#5\Ob!#5\%j!|%%`!#5\5f!#5\Jhp!zj%!#5\+p!#5\Id!#5\Je!#5\&a!#4_%!#9J$!#5/$q!#5\1e!#5\1e!#5\-r!#5\=g!#5\Or!#5\]r!#5\Bq!#5\/pO3S7s!#5\:e!#3,+!xB$c!#5\?b!#5\Ai!#5\6_!#5\3sO1S7t!zy'u!#=%$cp+02`!#5_0!s:$aQ7q!#L#R!#4S6gp!#E=$!#>R-!~t&^!#4P4s!#4P'_!#4P4s!#4P'_!#4P:s!#4P3_!#4P<s!#4P,_!#4P:s!#4P,!sK87k!tE-!tm+!#4K67t!#4C-_!#4C57uQ3U!sN$S7v!#4-:!#M#'S7!'7w+!s<+!#4--v!#4-%wQ7u!x27!wB0!w{/i!y+$!#9P0x!wa+`!wa5x!wa+`!wa;x!wa4`!wa=x!wa-`!wa;x!wa-`!wa;x!wa1`!#9-<xO1S7y!wi/`!#9-By!wO'z!w~$yO1S7{!w~;!%:^'S7|!w~,`!w~6{!w~&|Q7z!w|6!#9+Nf!#9+%n!#3Q$d!#9+5j!#9+Jlp!~{$!#9+,}!#9+Ih!#9+Ji!#9+&e!#8/%!zH$e!#8W$~!t6&Q!sS,!#9+/i!#9+,8!%D1%!#9+7k!#9+N80!#9+\!sb9!#9+-~!#9+/}O3S81!#9+:i!#9++hp+02g!#9+?f!#9+Am!#9+6c!#9+281O1S82!zw&83!#9+$gp+02d!#9+0!s:$eQ7~!#9+X!#4/0kp!#LQ$!#9+0!~H$b!#4+381!#4+'c!#4+981!#4+3c!#4+;!sS'@!sx=?!sK+A!sK<7k!tE-!tm+!#4+682!#3|-c!#3|583Q3U!sN$S84!#3g:!#WG'S85!#3g+c!#3g4!si%NQ85Q83!wk5!v{0!w\/m!xe$!#8e/86!wB+d!wB;6!wB4d!wB=6!wB-d!wB;6!wB-d!wB;6!wB1d!#8H;86O1S87!wJ/d!#8HA87!w0'8!w_$7O1S89!w_;d!w_,:!w_,d!w_69!w_&:Q88!w]4!#8FN!%ia%3!%ia$2!%ia52n!#8FI30p!#H8$!#8F'8;!#8FIl!#8FJ!%h1&2i!#7I%!z%$i!#7q$!$[x%!#8F'm!#8F1m!#8F-!$r-%!#8F7o!#8FO=!#8F]=!#8FA8<!#8F-8;O3S8>!#8F:!%j'+!#<q$k!#8F?j!#8F@3!%lx62!%lx38>O1S8?!zu'@!#8F$kp+02h!#8F0!s:$iQ8<!#8FX!#3h0op+02f!#8F2!}v$f!#3e:>!#3e3g!#3e<>!#3e,g!#3e:>!#3e,g!#3e:>!#3e0g!#8%9?!#3]-g!#8%6@Q3U!sN$S8A!#3H:!%Nl'S8B!#3H+g!#3H5A!#3H%BQ8@!wL3!v\6!wC-3!#30$!#8,0C!v{4h!v{=C!v{-h!v{;C!v{-h!v{;C!v{1h!#7b<CO1S8D!w'/h!#7bBD!vi'E!w@$DO1S8F!w@;!#ar'S8G!w@,h!w@6F!w@&GQ8E!w>2!#7`N!%a^%3!%a^$2l!#7`432!#7`J4p!#Fl$!#7`+!$OVI30!#7`I31!#7`&!#74%!y\%!#73%!$OV131!#7`031!#7`-!$OV=33!#7`O!$OV]8!$OVB8!$OV/8HO3S8!$OV:!uV$!#7`$!#<3$o!#7`?n!#7`A!%dV62!%dV38KO1S8L!zs'M!#7`$o!yb$!#7`0!s:$mQ8I!#7`W!#3I7!xx$j!#7f0!#3F1j!#3F<K!#3F,k!#3F:K!#3F,k!#3F:K!#3F0k!#7C9L!#3>-k!#7C6MQ3U!sN$S8N!#3%:k!#3%+O!#3%+k!#3%5N!#3%%OQ8M!w,1!v,6!vv/5!x,$!#7A0P!vL-l!vL;P!vL-l!vL;P!vL1l!#6l<PO1S8Q!vT/l!#6lBQ!v:'R!vi$QO1S8S!vi;l!vi,T!vi,l!vi6S!vi&TQ8R!vg0!#6jM32!#6j%:!}7$30!#6j56!#6jJ8p!#E8$!#6j+U!#6jI4!#6jJ!%\b&31!#5m%5!s3$!#6=$V!#6j15!#6j15!#6j-W!#6j=7!#6jOW!#6j]W!#6jBV!#6j/UO3S8X!#6j:!%^I+34p+033!#6j>32!#6jA!%aQ62!%aQ38XO1S8Y!zq'ZO7p!#5[%30!#6j/!s:%1Q8V!#6j^!~r17p+02n!#6j4!~o$n!~o;X!~o-o!~o;X!~o1o!#6=9Y!~g/o!#6=6Z!~R$YO1S8[!~R;o!~R,\!~R,o!~R6[!~R&\Q8Z!vV/!u^6!vG/9!wV$!#6;0]!u},30!u};]!u}030!#5n<]O1S8^!v,-!s{$!#5n?^!uk'_!vB$^O1S8`!vB:!st&!sU$a!vB+!s<+!vB/!+H}%8aQ8!+H},!#5lO6!#5l%>!|9%4!#5l5:!#5lJ<!{c%!#5l,b!#5lI8!#5lJ!%YQ&35!#4o%!x^$5!#5?$c!#5l19!#5l19!#5l-d!#5l=;!#5lOd!#5l]d!#5lBc!#5l/bO3S8e!#5l:!%[8+38p+037!#5l?6!#5lA!%^N63!%^N38eO1S8f!zo'g!#5l$!s'$4!#5l0!s:$5Q8c!#5l^!~K1;p+032!#5l4!~H$2!~H;e!~H13!#5G9f!~@/3!#5G6g!~'$fO1S8h!~';!$:t'S8!+EW+!s<+!~'/!+GJ%8iQ8!+GJ=7k!ux0=!w/$!#5E0!$/d034!#4x<jO1S8k!u^/4!#4xBk!uD'l!us$kO1S8m!us;4!us,n!us,4!us6m!us&nQ8lO!#4vV:!#4v%B!{C%8!#4v5>!#4vJ@p!#AP$!#4v+o!#4vI<!#4vJ!%VS&39!#3y%!x7$9!#4I$p!#4v1=!#4v1=!#4v-q!#4v=?!#4vO!,t|]8!,t|B8!,t|/8oO3S8r!#4v:!%X:+!#9I$;!#4v?:!#4vA!%[P63!%[P38rO1S8s!zm't!#4v$;p+038!#4v0!s:$9Q8p!#4v]!}|2?p+036!#SP6!}y%6!#4Q9s!}q/7!#4Q6t!}\$sO1S8u!}\;!%Mv'S8v!}\,7!}\6u!}\&vQ8tO!#4O0!#3['!uN/A!v]$!uN1S8w!u+/8!#3wBw!tj'x!uA$wO1S8y!uA;8!uA,z!uA,8!uA6y!uA&zQ8xO!#3uT>!#3u%F!zB%<!#3u5B!#3uJDp!#?Y$!#3u+!+?AI3@!#3uJ!%S4&3=!~x&!w`$=!#3H$!+?A13A!#3u1A!#3u-!+?A=3C!#3uO!+?A]8!+?AB8!+?A/8{O3S8!+?A:3!%Ts+!#8H$?!#3u?>!#3uA!%XB63!%XB38~O1S9!'`r$1S9!$RR$!~f%<!#3u0!s:$=Q8!+?GU!}J8Cp+03:!#3r1!}G-:!}G691Q3UQ90O1S92!}2;;!}2+93!}2,;!}25!si%NQ93Q91!#3K/!~]5!u32E!v?$!#3W194!tF'5!tu$4O1S96!tu;<!tu,7!tu,<!tu66!tu&7Q95!#3#SB!#3#%J!yL%@!#3#5F!#3#JH!xv%!#3#+98!#3#ID!#3#J!%Oy&3A!~&&!w0$A!~R$99!#3#1E!#3#1E!#3#,9:!#3#=G!#3#N9:!#3#\!sb9!#3#,99!#3#-98O3S9;!#3#:!%Q`+!#7R$C!#3#?B!#3#A!%U/63!%U/39;O1S9<!zi'=!#3#$!}s$@!#3#0!s:$AQ99!#?vX!|~@!uj$>!|~3>!td%!|{$!#{`$!|x8>!|x'!|u,>!|u53UQ!u]%!s6$!sk4!%Wg'Q9=!#30'!s_'!t|2I!v<$!t|3?!t'=@!t'+!sB/!sX%!s\$!~POF!~P&N!xu%D!~P6J!~PKL!xG%!~P-@!~PJH!~PK!%M#&3E!}S&!v\$E!}{%A!~P2I!~P2I!~P/B!~P>K!~PPB!~P^B!~PCA!~P0@O3S9C!~P;!%Nf+!#6{$G!~P@F!~PB!%R563!%R539!+tZ+9D!~M%!#3y$!~M1!s:$EQ9A!~MS!|C:Kp+03B!#>N2!|@;!tr+Q9DO2!'I23!sT2!,\?%S9EO!'jz$IQ1{Q9!+n4$!'>\%>!#4';P!ue%!th4S9F!su0F!su%!'J923TQ!-xd$N!'J6$3T!'J633V!'J65!'J351!'J</Q60!'Ii0yQ63O1S9GO2S9HQ67O3Q!'I\@!s+/!'IN$f4!'Im/6O2S9If7!'Im+S9JO4f2!s7,f1!sn87!sn07O2S9K!sn1LO4f3!sb1!sR$5O2S9M!sR/!s^1N!'KBdkQ5f!'S5,9O!'Ilc!'eJ'QO2S9P!'Jkg!'M2&9PO3g01TQS9Q!s<'!'^k'A!-y`$9R!z<%!'g:'P!za%SO3S9T!t]g9TQ!tM,eQ5tO3S9U!'MLm!u1%8O2S9V!s}4!'jM7Q9O!'HUF!tt+!'MZ&!'M^P!s+$Hi2I4__x5!s4$Ii2J4__x6!s4$Ji2K4__x7!s4$KQ!}i8!~M$f0O2S9W!s3&7O2!#A4'f2f8O2Q1Xf6!|;%XO3!sC,7f!v5$YQ1Xf4f5!#@H$H!sj+!#?q%!|H%ZQ1Nf5Q9X!#3W2!s+8!'N^7!s+$I!s+$J!s+$Kf0!#7Y5V!#9K%!#>\+[O3S9\O1S9]!#BM-MO1!#@j1!s>-O!$Ie$3WQ3Y!+^229]!#:$&^f5f:f>p!&nl%3KO<!'K}@i2L5cstr1!s5$L!'L44!#CH+!#EO=Mp+03D!#8J4O1S9_!#NV%_Q3ZO!'}X$Vdp!#:i&Ip+03Op!#;p&Fp!'M&%3E!t/0N!s9$!t//S9`p!#Sv&>p!#H#'p+01Dfkfgfcf_foOB!#AO/K!#AO1!#@~%!tC$O3S9a!#AR=M!sR,N!#AU=6EQ9aO1!#@y,a!#@yA!tY'!uz&1LO3!s,$Q9`O<!#>_$!u;0!%e013L!tg,MO3S9!%23=3N!sR,O!u;Bb!u;0b!u;H!x$$H!tX&!s,$!x40!xV$F!y=0!uW$!#I/OL!#I/%T!{v%J!#I/5P!#I/JRp!#Dl$!}Q,!,C5I3N!#I/JO!#I/&K!vB&!u{$K!#HZ$!,C513O!xI2O!#I/-!,C5=3Q!#I/O!,C5]9!,C5B9!,C5/9cO3S9!,C5:!uV$!#I/%!~@$M!#I/?L!#I/AS!#I/6!#4f39!,C50!#4j$J!#I+0!s:$KQ9!,C5R!x7+N!x72!}-/O3!x7Ep+01R!}WA!y80p+01PO3S9g!}l0g!}lH!zP%!si&!s,$Q9f!}P&!tv;R!tF,S!tvGP!sV,QO3S9h!tv0h!tvHPp!#3i%1Q!tv%Q!#3d/S!x7$!#3d2!#3bOP!#3b%X!z/%N!#3b5T!#3bFQ9!,\EI3R!#3NJS!#3N&O!v+&!ue$O!~y%i!#3N1S!z=2S!#3N-j!z=>U!#3NOj!#3N]j!#3NBif0Q9\!#3@:S!#3@+Rp+03Q!#3@?P!#3@AW!#3@6MQ9^!#3%$Qp+03N!#3%0!s:$OQ9iO!%O%T!w=4T!|+,U!|\GS!sV,TO3S9k!|\0k!|\H!yV%!si&!s,$!w5$!~R%!t8+!th/O3S9l!t80l!t8HTp!}s&1U!t8%!%FI/3!#5w&!}n/!}lPT!}l&\!x[%R!}l6X!#>PJZ!xJ%!#>P,m!~$JV!~$KW!~$'S!v>&!wU%!}S%n!~$2W!~$2W!~$/o!~$>Y!~$Po!~$^o!~$Cn!#>P/mO3S9p!~6;W!~6,!uv$U!~6@T!~6B[!~67Q!#>P3p!#>P0Up+03R!~M1!s:$SQ9n!%NzR!|W'V!|W,WO3!|T/!xG0p+01XO3!|fH!}}+!sX$+01XQ9pO<g03XCS9q!|OMW!|O&_!vt%U!|O6[!|OK]!w^$!|O/r!|OJY!|OKZO1O3S9s!vu$!v&&!}n$!/6K$9!,LM13Z!|R2!/6Q-9!,LM=3!/6TO9!,LM]9!,LMB9!,LM/9rO3S9!,LM:3Z!|R,Yp!#5S$!|R>W!|RB^!|R7!/6f39!,LM03Xp!}s&!|R-!s:$VQ9!,LMMp+01]Q9q!{%DV!{%&^!~w&!{%0p+01^!v8$!{+6!z;$1^!&b>93\p!#<^$!{6,wO!$DM1!sj-!&Rn<p+01`f1O!&Cz%3X!{TKY!#8}&U!#8$'!vy&3S9x!{Q2Y!{Q2Y!{Q/y!{Q>[!{QPy!{Q^y!{QCx!{Q0wO3S9z!{Q;!%gn+!yt%W!{Q@V!{QB!%hE63!%hE39!-%q+9{O7S9|p!#73&T!{W1!s:$UQ9x!{WEp!,/f${!{F;!%tG%3!%tG$3S!{F4]!v,%!,5N$!{I8]!{I;[p!#O7$!{I,!%=S'S9~!sm6!/V-':0!{O9_!{O-!%t{5S:1!{R9X!tB$:2!vj$!zX&!xF$T!uO$O3S:3O3S:4!{[0!%u/13X!#<9+!sY$5O3S:6!{a<Z!sU,[!{d:S:7!{g0:5!{g]!sb9!{g-:3!x4&!{j+}O3S:8!{j%!/TtB!ul%8!|73!%r;+!zT%V!sN%!|:3!u{'!#>F$!|=B!%ui63!%ui3:8!#8h0!#QW$!tM%!|:-!s=$TQ:!&s$1S:9O2S::O2S:;O2S:<O2S:=O2S:>O!|D$UQ4{Q9~Q:>p+01IQ4{Q:0Q:=p+01E!s4$1Q:<p+01A!s4$4Q:;g03X]!yT,Q!z0':3g02L!uS$!z50!+D@$g:S:?!#6g+f0O2g03Yk!vb$NQ!,Q0$Q1H!+lU%W!+=t%O2Q!s]+ZO1f1O2f0O3Q:?Q9sf1O2ei2M2Hx!~g$M!s+$1O6!tz$6Q::f9!s1$7Q:9f5g03ZES:@!#3&$me!-Ye+Q4fO4S:Ag03[R!z%%!{>&!zhMp,2H!-i=$g03\nS:B!/jz'S:CQ1}Q:Bp,1Sg01j\S:DO2S:E!s=%!,Iv1:F!s='!,IU/:G!s='!,%$,2S:H!s=&!,HT0:I!s=&!uZ/2S:J!sQ$!,G?0:!tr$LO2S:MO2S:NO2S:OO2S:PO2S:!&<1$Q:CQ:QQ!v]$!#;>0p+01\O3!vl1f0!sW&1}Q:EQ:P!s`0_!s`,`!s`7!sW$1}Q:FQ:O!s`0c!s`,d!s`7!sW$1}Q:GQ:N!s`0g!s`,h!s`7!sW$1}Q:HQ:M!s`0k!s`,l!s`7!sW$1}Q:IQ:L!s`0o!s`+20!s`7!sW$1}Q:JQ:K!s`/43!s`,4!s`7JQ:Kp+03h!#5'F4!'hf$g03^?S:Rp+042O1!tG$!{t$+0!,XO$Q:D!#;A$!s=,!,200!sB3|!sB>!,0f-!sB2!,/=/!sB2!u`0Q1}!#zz+!,/S+1O2S:SQ1N!#zt$!s5$TQ4!zq$U!#zT%2O2S:Vg03_VS:W!t,&7f4f3O4!#7<$S:X!#7E'000i2N4len'pB112Ni2O2P!s2%O!vY%`bS:Y!tu+!0#,'TO2S:ZQ!0%s&!s5$[!u0$g03b2S:\!w5-!#}>+o!uB0]Q1NQ:TQ1uO2S:^Q!th1!t`%!tZ+Q1l!wa53!s?/!v~/!s?1!~W/!#}v%Q1tO2S:_!sK&3!+xk-t!#:`&O!#Ba;!zt08!zt,9!zt7!z9$4!z925!z995!z9>5!z9>5!z9>5!z9>5!z9;:SQ:UQ:VQ!y]+:!y]1`!ws?!yJ+5Q:ZQ!y1&Q!y+%5!y+/:]Q:^Q!ssA!wi%5!xh;5!xh;5!xh3!x]+6!x]S!vQ/6!x$96!x$>6!x$>6!x$>6!x$>6!x$M;!x$1a!x$H6!x$56!x$6a!x$E6!x$;6!x$;6!x$<7!x$P!}]0<!}],=!}]7!vw'8!xN99!xN>9!xN>9!xN>9!xN>9!xNM>!xN1b!xNH9!xN59!xN6b!xNE9!xN;9!xN;9!xN<:!xNQ!vO/:!wg>:!wg>:!wg>:!wg>:!wgM?!wg1c!wgH:!wg5:!wg6c!wgE:!wg;:!wg;:!wg<;!wgN!}50@!}5,A!}5?<!x5>=!x5>=!x5>=!x5>=!x5MB!x51d!x5H=!x55=!x56d!x5E=!x5;=!x5;=!x5<>!x5O!vM/>!wI>>!wI>>!wI>>!wIMC!wI1e!wIH>!wI5>!wI6e!wIE>!wI;>!wI;>!wI<?!wIL!|V0D!|V,E!|V?@!wo>A!wo>A!wo>A!woMF!wo1f!woHA!wo5A!wo6f!woEA!wo;A!wo;A!wo<B!woM!vK/B!w'>B!w'>B!w'MG!w'1g!w'HB!w'5B!w'6g!w'EB!w';B!w';B!w'<C!w'J!{r0H!{r,I!{r?D!wQ>E!wQ>E!wQMJ!wQ1h!wQHE!wQ5E!wQ6h!wQEE!wQ;E!wQ;E!wQ<F!wQK!vI/F!ve>F!veMK!ve1i!veHF!ve5F!ve6i!veEF!ve;F!ve;F!ve<G!veH!{60!$Mo+2M!{6?H!w3>I!w3MN!w31j!w3HI!w35I!w36j!w3EI!w3;I!w3;I!w3<J!w3I!vG/J!vGMO!vG1k!vGHJ!vG5J!vG6k!vGEJ!vG;J!vG;J!vG<K!vGF!zR0!$Gn+2Q!zR?L!vmMR!vm1l!vmHM!vm5M!vm6l!vmEM!vm;M!vm;M!vm<N!vmFg03cNp+04Sp+04Q!#ub$4!$D064M!$^2=4!u}%!$@E/!#u~-4Np!&u'%4GfN!v4$!#sl$y!w`+O1S:m!,>L%f0Q1XQ:mQ!,=H$!x'/2S:nO1S:!-^t%Q:?!u&&!&ut64O!u&?X!sH$!u&9!#g+$pg01Z?S:q!u$${g01Z[S:rQ1XQ1Og03e0S:sQ1OQ4L!0b;+S:t!-@J&!-@>$:uO2S:vQ:s!u@,!s:%wO2!s^/xO1S:yO1S:z!vA-XQ:w!,\PS!,[pDS:{O2S:|!,6g$Hf3!t8$|!,c4$!$'O%4f1Q:xg03ePQ:x!,g9$g03enS:}Q:tQ!-C/$!uB%~O2S;!{T$!$dO%!,G:$Q!u[1!t#'!,h,%:}!v1-!sh$1!sh2Q;0!y'%!sh3g03fKS;2Q!w5&9O1S;3O2S;4!$%J&0Q;3!,tp$;5O1S;!0j]$0!sX$XQ29Q;3Q!u?%!s_%7O2Q1K!s6,8!$'q+S;9g03flS;:!sF,;!#kv%!s4%<!ww'IQ;8!vr$Q;8!sB$!$jq&S;=g03gSS;>!sk,?!sO$!tv$2S;@!sk$!s7$!sk%NQ;8!sB$!sk,Ag03h:S;B!sk,CQ;5!ui'7!ui$!sS'Dg03h`S;E!sS,F!sS-8Q:!~x+S;G!sd$!s=$10Q;!#rZ,!s`%HQ!vb+!s@+!vh/!sU2I!vn%!s<2J!vt/KQ;:!sG3LQ!vj0J!vj&J!vj2MQ;>!sa3NQ!v`0J!v`&J!v`2OQ;B!sa3P!v4-I!va0QQ;E!sT3R!sT-!#=C+!sZ,S!sk$!sC$10f5Q5QQ5RQ!,aa$!u=%Q;<eS;TO1S;UQ1}Q9W!#5O$!sD%S;Vf=Q!sE%W!v'+!$rM$Hf!ym%S;XO2S;Yg03iFS;Z!sM&:|fBO2S;[Q1HfB!~4%Q:zO2S;\O2S;!&{3$Q!sF0g03imS;^Q1IQ:xO2S;_O2S;`!tY%ag03jJS;bQ;[Q;]!sa1Q10f0!$'n$!ug$^!$ta%!s9%S;cQ:xO1S;dO1S;eO2S;fO2g03k3S;gQ;[O1g01K:S;h!~X$!,O}$!sy-!,Ds&;gQ1H!,^L$O1i2P1y!sH$P!t6'ifBfBQ5QQ10fBO2Q;\Q;fg03kQ!s~'!s%/X!u,1!s18X!sS&!sz$g03l!|&$!s1%ZQ1X!t[&4O2i2Q1m!s]$Qi2R1n!s1$R!w>$|!se%Q:|O2Q:zQ;eg03m>S;jg01K_S;k!td-{!s%$!t\8;k!so&1{f0O1!v~'Q:yQ;dQ;j!vA$!sr':r!sl0{Q;cg03mcQ:xQ:x!t`'xO2O<O<OBS;lO<O6fAO4Q!x[$nP!xw,mQ1n!|a&!s:&!{^'_Q:x!&k>'NQ:x!|t$!sD,1I!0T1$S;n!s5$0Q!,mM$!#;c$4>O1S;oO1S;pO2S;qQ!,mR';pO!,mR'4Q1i!s7$S;rO!,Qz0;s!,lu%!,mE$;p!,mE+!up$9S;t!,m?/!sh0!sF$up-0!,eG,!s%'!%/Q19H!s/%g03o2S;v!s1&[!s-$40<!#=W&;wQ64O3!%0/&5!%0822z!sM%xg01V6S;y!$6H$V!v:$!~0%zQ66O3S;{O3S;|!,{u$!%0^F69!%0,79M!,SD-S;}!%/'Ea!%-KZ6<!%&`&!,lZ97O6S;~!%+#E!s=8g040Z!tjVj!v|+<0Q9QQ5k!%'`&6S<1!,M<It!%-F'g01SKS<!xB$<0!,SF$6<!,fM-!uTC!w#:!vR98O6S<3!%04AVQ5yQ<0!%-0'!w#YQ!v+L!,V&$!%1L$t!w$&4KO2S<4O3!,YM&!#FV'<5O3!%1}+!vX,gO3Q9V!vX8!%5PE!tL%mQ<5!sh-!%0uX!s+$I!s+$?i2S4__p!#6]$S!~}9!#<}'4O2f5O2Q;5g01j?S<6!#4I%<7!#5]$f4!#AV'f3O2f6!#A2+Q1}f8Q1Hf5!z[&8O2Q!s^'Q1OQ1Xf6!vt&9!vl,!sv,4O2f7!sv/!#HE,4!te$!#GZ/1!#Q0-!#Q<0!%1D@?!s+$S!%A}&f?O2Q;Xf8f?!#A-'f9f@f7f>f6fEO!w3%@i2T!,sD%!,s/$Ti2U!s7&!%0,$Ui2V2z!,t'$Vi2W2H!s2%Wi2X3Hy!s\%Xi2Y2H!s2%Yi2Z2H5!s2$Zi2[2!,t1%[i2\2q!s2%\i2]2H!,t^$]i2^2H!,Zl$^i2_2H6!s2$_!sh'`2H!,oS$`!s+$0i2a1q!s1$ai2b2H!,WK$bi2c2H!,hO$ci2d2H!u6%d!tc%!s+$FQ:wg041>S<!#FM,:uQ!#Bt-2O2S<;Q1Hf2Q;\O2S<!$mv%!s;+!#BN$<=Q;bQ<;Q<<!sA,fO2Q;gQ<;O1Q!#Aa<;if2!,zu$!-#2$!#A<$Q!#=v%1O4Q<=Q;mQ!#=$'!,\q3!#8z$!,q<G!}@'!~M$:uO2!#8M'!}59!z`&:uO2f!wt%@S<>i2e2z!s5%e!vp-XS<?O3O6Q:vQ<:Q:tQ:uQ!s9%O2!/|+$!v:'!#F`%!%iA&!#T\$:w!}`-Xf0Q:{O2S<@!,az$H!}O%<@!#Ps%:v!#Ps2!#Pw+f0Q;1Q!xF2<>!tk$!#TQ';1!t/&A!#SV/<A!t/+Q;1!t05!t{'v!t{,<A!}r%Hf5!sh/!tT$!tq?0!vE-!tk/<A!ui1!t`';!sw9Q;HQ;KQ;LQ;MQ;NQ;OQ;PQ;QQ;RQ!#LD0Q;4Q;9Q;;Q;=Q;?Q;AQ;CQ;DQ;FQ!#PX2UQ;VQ;WQ;YQ;qQ;sQ;tQ!#B[:!#B^&g041gS<B!#A|3yQ9GO1S<CO1S<DO2S<E!sJ0<CO2S<FQ65!#At$!%Kx'6!s/&<FQ;x!#B8'O2!%LI;2yQ<DO1S<!t>$HO2S<I!sJ&;!wy$;w!tB'GO2S<JO3S<K!sH'y!s+$z!#DB$!#CS1!t?$!uR+!s|+<K!th+!u+49H!u+A!u|+<F!tP39H!#El-;{!-B#&!#E01!s;&!#E6;9IO4f1Q!#Dt~!%LA&20O2S<L!#3X&<3!#@c~!#@c4eQ<4O3S<MQ!#@K99VO3Q<L!#C}{9O6S<N!u$A6<!#C}~!#C}5e!#CL6t!#F~j!%QME!#EB&!#6i$OO3S<P!%S\/!%NXDy!u7'P!-+R/9V!u@%<5!{k$!vpJg01U8S<Q!u^mk!,qy0!sS@<MQ5fQ<O!t|,!tAX!#H|'!#h-N!-E@=!s%96Q1Z!#haB!s$ES<RO2S<S!vDSg01Sn!ud-iO2S<TQ15Q;oO1!x_-!%UUD!t;AO!zMT<S!tK,8!%V%\!#L2,J!#L8$!#L0?0Q1}Q9Zf6!#K;43Q4K!#>V-!#K8+5!#K82}f9Q1Hf6!#cY&!#Le'5!s[,6O2f8!s[0!#Bq%6!}}&U!#@-0U!#@~%7!tj$!#@+2!#\z%NQ1I!sF%NQ<9!so$O!#\v&<R!s@-;r!s_'!#HT${!sB%Hf6Q<RO!#M/@!#M;NJ!#MA7<O2Q<8f5f<f6f!$Bk+fHf4f;f3fBfCfgO>!#G2$i2f6__sat!#Lu$!-DH$T!#G9,Z!s+$[!s+$\!s+$]!s+$^!s+$_!sJ-!#L>%!s+$a!s+$b!s+$c!s+$!#L#/i2g2Hy!s2$g!s+/!vO%g042S!-'+$Hf2g04!/oA$S<VeQ<V!#F<%2@p+04QO1Q10Q:?!$tu&!-^Y&!-Rw&4\O2!s,%4S<W!sL2!$QN'S<X!sA&!-`]Q4R!y=$!-`]D4RO!-`]N!#y6<[!ss$!#y67!-`]&O3S<Y!#B7&O3f4!#vW,!-d;'p+03iO6!vY?[!vY%[!u%+!vD,!-ooE!vD/Q!vDKQ!vDjZ!ss$!vDB!vA-3!#M+'!xE+Q!ynA]!v;%]O4S<Z!v>E4k!usES!usj\!ss$!us@S<[!uv05!#O;,!-fm'p+03f!y9/!|O+!u_?lQ!z;3!vx'!u[,!vx@^O2S<!u:$^!z8G!-g:-!vU`]p+04T!vU7S<]!yM96!vU/:!vU<Z!u<OnQ!wb5!#9x+<\!#9B+1XQ!vF'!#:F0p,1S!sM/!#5>&2S<^!#:o0!$1n&!sT,4?!sH2|!sH4A!sH2~!sH4D!sH1!{Q'!sH-G!sH1!#:C'!uS/!#XI'4fO2S<_!s{2!xB'!sZ0!xX,<]!v4&<6!s/%!s$'Q<6f!#>P'!z3'_O2S<`!%m{$Hf7!vz$`!s?&!s[$!%|g@4!+,S%S<aO!%{p,<!1$S$!%|gB4bp!$2j$!z93S<b!su0bO1S<cO2Q5>Q:nO1S<d!sD&:oO2S<e!%}'44g!%}'04g!%}'34i!%}';!#CO$!#t^G!#UW'!#tg&Q!-H7+5!#VC%O!#s_I5rf5!#s_5!#sv$!%|k/5!#sz+!sX-!s$%!#V,wj!s+$7O2Q5fQ!%we'S<fQ!#skG!tA9!#pzB!#WE$4>O2S<!#I62!#RXw!-Ih$=!#p=$5fQ<!#J{'<N!%~'h!s+$9VQ6:!-X3%!#ws/S<h!t3ag!su$!-J/&S<i!suD!-U_,!#Xl8:O6S<j!#MEi!#M?%i2h4__p!-^`$hi2i4__p!-KN$i!}2?!#4l$57!#lM$k!#8r$}f7!#f@$!#K'$!#59+6?f2!#rf$f!'EY%1XQ1Xf5!-Kg'!#L'%f4Q6?O2!%%2%5O2f>!#Kqi!#Kk%!s+$h!s+$if0Q<6Q!$1J&!#70'j!#B7$j!u9%NQ:{fBO2Q5<fB!%%b%!-Lq'!-]2$4jf9f?f!#Dn$p!#A6&^O?!wS$!%{}=j5cstr!#pr$j!s+$!%|'4Y!wR$Ff0O1!#<M0!#8x'!#<A;!sH+!#<A;!sH,!#<A:!sH,!#<A:!sH,!#<A:!tx,!#<0;!#;=-!#AbG^p+04U!#E97!#<c9!v[0!$8`'!v[<!sH+!v[<!sH,!v[;!sH,!v[;!sH,!v[;!tx,!v[<!sI+!v[K_p+04V!v[L!#@>,!v[$!-zB$f9!v['!#@$A!+AP%S<l!#?1/l!#@$Hdp+04[!#@$6m!su0mO1S<nO2Q<dQ!#?m1!#q2,!#?y%k!#?y1k!#?y4m!#?y5!#5g?!#?y7J!#?y,4O3S<o!#or0!#o,84!#@55O3S<p!&>SE3!s627Q9IO4S<q!&=20!&>I9!&?9&9L!&=_/<rO4S<s!#A3+!t13MO4S<t!sZ/!#A6]<fQ<NO7S<u!#?Av!#c3%!&=+'6Q9!/kp%S<v!#e2Hv!#A81S<w!#A;w!&>x,20O1S<x!tu%yQ5fQ!t{P!#ll%!&=Q&4JO2O3S<z!#CKK!#l\P<j!tcBz!#l2f!#j/$<y!u~+!#Am8;O6S<{!u[H!#CzC!#CMf<O6!#CD$S<|!#inkK!#C[-!#CS$!#CKE!#CQ&<kf7O2S<!/me&:{!#=K,RO2O2S<!%Zc$Nf6!#9f+!&@G$!#:1$f;Q1NQ9Y!#hd37O2f!&+6%!#C}&6!#C}$!#jw%!&A;$1Of6!-iA06O2fA!#Cr4S=!#i$dK!#DA:S=1!#DD%NQ<^Q;rO2Q4=Q5<fEQ:!10k%!#D17mf:fBf;fxp+04T!#<S'aOB!#D3,!#D,1k!$8#$!#i$%ki2l!s7&!$6$$l!#DFS!#@L+!#=9'!#@L;!sH,!#@L:!sH,!#@L:!sH,!#@L:!#>i+!#@L;!sI+!#@LJ`p!$eB$!#@LJ!v<5:!tA%:!v<=!sH,!v<;!sH,!v<;!sH,!v<;!sH+!v<=!sI+!v<Kap+04X!v<J!#\x-!v<+;!tA%;!v<'!#CeA!-DC%S=2!#Bn-=2!#CeHfp+04]!#Ce5=3!su03O1S=4!#CeIm!#Ce1m!#Ce4o!#CeW!#B`I9MO4S=5!#BNR9IO4!&ZO0!#AyD!#AZD!#@&~1AQ4I!wu%6!#?zY=6!$/|&T!$4s&1O2O3S=7O3S=8!#@0~!#@0==8!#@0l=6!#]R'!#?m0!#>>~!#>>L<}Q!#=s'!&Wd$=9!#=v$1Xf7!#vE$f6!#6M0!#>+$1Xf8!sF&7!sB$!#>:28!#>:$S=:O2Q!#=N~S=;!#=N'4?!#=N$!~M%!#5,&!#Z`$G!$xw+!#z#+!#=h8of:fDf;fvp!$wO&ap+04c!#=h<!#=]$!#=R[|!#6~3!#9r:!sH,!#9r:!sH,!#9r:!sH+!#9r<!sI+!#o=0cO!#9?5!u=5<!sd%<!u==!sH,!u=;!sH,!u=;!sH+!u==!sI+!#<1Jcp+04Z!#<1G!#<//!up'=!t?%=!up'!#</A!+ku%S=<!#;8/<!#</Hhp+04_!#</6=!su0=O1S=>!#</Io!#</1o!#</351!#</n!#;r$!#VS1<qO4S=?!#<&,!#W$$!#W<'=@!#;f~!#;fg6Q46!wT%A!#;fZAQ!#;P$B!#;P~!#;P>B!#;PmA!#;P~!#;PAQ!#8r-A!#OB%@Q5<f!0DD+!#8dB51f:fFf;ftp!%/1&cp+04e!#8d{~!#3[3!#6':!sH,!#6':!sH+!#6'<!sI+!#8B0n!#5P4!tq5>!sb%>!tq=!sH,!tq;!sH+!tq=!sI+!#7vJep+04\!#7vE!#7t/!uL'!#t=$f?!uL'!#7tA!+RG%S=C!#6}/C!#7tHj!#?N$!#7t5D!su0DO1S=E!#7tH!#7Q%!#7t'51!#7t43!#L}orf7Q<t!#7_2=?!#L?~!#L?h47O2S=F!#7RZF!#L:24I!x2$3S=G!#7e~!#7e>G!#7emF!#7e~!#7eND!#7e%BQ5<fK!$C:,A!#7e@3f:fHf;f!}a$Z!~{+g!#7ez!#5P'!#3L+!#5P:!sH+!#5P<!sI+!#5P/=4!#4u2!tM5@!s`%@!tM=!sH+!tM=!sI+!#6wJgp+04^!#6wC!#6u-!u$+A!t;%A!u$'!#6uAa!#5~&H!#5~/H!#6uHl!#=_$!#6u5I!su0IO1S=J!#6uI3!#6u13!#6u45!#\tu!s+-9I!$9|/!#\}-3!s>:1Q!#G|~!#G|i;O2S=K!#7KZK!#7K%!ss&:O2!$]v&a!#7S&L!#7S~!#7S>L!#7SmK!#\d~!#\dl!#\[1f6!wN%!#4x,!#\[/f7!sF&!#\[&!#\J~B!$85,NQ4G!#9l%FQ5<f!%Uq-:!#9l@5f:fJf;fpp!$8'&gp+04i!#9lz!#7{'!#6C'!#7{<!sI+!#9J0>!#7H0!t%5B!s^%B!t%>!sI+!#8~Jip+04`!#8~A!#8|-!t\+C!t9%C!t\'!#8|A!0>W&=M!#8,/M!#8|Hn!#>v$!#8|5N!su0!39-$!#8yF5!#8y15!#8y47!#Hps!#8x/J!'HS:!#ny39Nf4Q<r!#ng~!#ngw1:!wj%O!#9-ZO!'HA,A!%XH$=PO!#nk%Q!#9$~!#9$>Q!#9$mO!#IU~!#IUC!$&X,_!#6g%HQ5<fOQ4!2Iv/!#6`67f:fLf;f!}Q$^!#3R'k!#IN{!#5;'!#4$'!#6>0E!#4`-!s]6D!s]%D!#5rKkp+04b!#5r?!#Gn/!t8+E!t8%E!to2J!s]&!#6$Ae!#51&R!#51/R!#6$G50!#;2$!#6$5S!su0S!#6$K7!#6$17!#6$49!#6$W!s%2!%4J>HO1S=T!u%$!$C,1!$Bd-<o!$[w1!sx7=T!sk,IQ<E!$C?7!$C<M9Mf<!#7b/<!sU8<!'Yv%:O2!sJ-9K!sc1!$$D4!sk89!sk$4!sJ1!s@$<O2f6!#9M,!ti12!t&7!s^$;O2!sR/!s23!sP-8!sP1!$Deb!$<`9>!0@|0!#:]~!#:];!#9a$S=U!#:]ZU!$&=&2O2S=V!%0}L!#:PQ!vb:?O6!u`B!tu+x!uo-6Q1g!~{%gO3S=W!$`\%!#;6h!']i'!u&:@O6!v>G!uMA!'ah-6Q!$HQ%=X!tI'!t&`!vQ%VQ=X!%;u-9SQ9PO3S=Y!t3g=YQ9QQ=W!srJ!$G&~!$G&+A!$G&&!s$1!#@,di2m4__x8!s4$mi2n4__x9!s4$ni2o5__x1!%O`$oi2p!s5$!0Ix$pi2q!s5$!$vO$q!s+$!$GvX!s%2}Q<k!$$S$}Q!$H&$!$%'+!$dV,f<!#qs-f<f!16@%!#SJ%!1:J%!sC%9f:O2S=Z!$1%5=O2f!$'7%NQ1I!sz%!'b{&=f>O2Q=ZO!'c7,:!$+V$X!tN%O3!t6%!t4$!$Hu$8O2!$?m$Nf8Q1Of9!$Hu09O2fI!#Tl=!s+G!#U8Nm!s+$n!s+$o!s+$p!s+$q!#UVDO!#Em%NQ5<fQ!#B+,!'d_358p+04o!#A00S=[!#Cj1=[!#CI$!'d>%!'dt&4oO!'dt74!+\z'!#G,99f:fNf;fop!19&&ap!'J|%!$Fu$kp+04mOJ!#G<o<6!#ES&n!0ec&!|1%Yf0O1n20!s<'2110!s3&!sF?1!sFS1!sF~!sFZQ<6ei2r3Hin!vN$r!s+/i2s4BAN!vn%s!sq$rQ2ZQ:pO1e!s5$g!s+$Pp+01cf1fjO;i2t3_H!'nR$t!s+$_!0iy&!tN+!0iy'!wc%i2u3_H!$qC$u!sSEv3_H!$q~$v!sSEw3_H!#5@$w!sSEx3_H!#5|$x!sSEy3_H!s3%y!sSEz2_!#7k$z!sR?!%<`${3RA!'qn${i2|3RA!'r1$|!s`+0!t4;}3RA!w@%}!sSE~3RA!w:%~!sSD303RA!w:$30!ucD313RA!w:$31!sSE23RA!w:$32!sSE33RA!s3$33!vfD345SZmem!sU$4Q:A!&=r-!'=C&p!0>m$S=\!%/'/!&=7%Q4{!'46+=!-&K]=!-&KB!tc'!'Ll%!tb%]!s0$Q9zO<S=^!sw$!'4?EZO8S=_!'=SC!sQ%5S=`!t#$!'4E0\!'=\=S=aQ!'4H$!'<{-!su%4S=b!'=%3=]O4S=cO2S=dO2S=eO2S=fO2S=gO2g0452!ur+WQ=\p+03Mf:f6f2Q1>!#do1Q!3d$+!#dq%g046Sp!',t1!y3$!{p%F!s+$1f0O9Q4{Q=^Q=gf1!s1$_Q=fg0483!tN,p!'Ml+!1Fb%3SQ9{p!'hv'p!0D@%!,<^$gp+02fp!/75&6p!']C&Pp+03Of>f}OD!t:$`Q=efi!s1$aQ=dg049R!tEM!'^?$!'yb$!tG-f}O?!sy$bQ=cfhg04;4!s{+]!t$+U!t$>L!t,/fhO>!#QS&O4O4i354SS!%pn$35!s@/!sF'64HDI!}H%6i375Hrod!s5%7!#3[11!~+582G!sR%8!sR'1!sR<94Hag!sT%9!~Y21!~Y28i3:2Ho!u'$:i3;3_H7!s_$;i3<3Kao!s3$<!tnE=4Kout!sT$=!sTE>3_H6!sS$>!to?!zQ+t!sLHu!sLHv!sLHw!sLHx!sLHy!sLHz!wqBFi3?3HKO!vU$?i3@6HHEAP'!s6$@!w:EA2Hk!sR$A!sREB3Hgr!sS$B!z,+!u2:i3C5HROM!tV%C!uaCi3D4Hrod!sT$D!sTEE3Hag!sS$E!sSEF3Hf!u,%F!sSEG2!#<g%G!sREH3A!#P0$3H!sSEI4HAF!v,%I!sTEJ3HZ!sS%J!sSEK3Hms!sS$K!yjH2!sL7!sO%!sL-3!sL=i3L1e!~|$Li3M4HW3'!s4$Mi3N4ALo9!s4$Ni3O4HW2!sB%Oi3P6HLIVE!s6%Pi3Q5HL!v2$213Qi3R3HFc!u=$Ri3S3HA!s3%S!zW?212!#To$zi3T3Hsp!sY$T!|CEU3Hol!sS$Ui3V3H!#5&%V!{lEW4E!#5&&W!sTEX3Ein!sS$X!x7EY2Lh!sR$Y!sREZ2L!uc%Z!sRE[2Lw!sR$[!y6Ht!uMC!s+$u!sLHv!sLHw!sLH!#6V~!#6V5\4Elb!|f%\i3]3Eh!s3%]!xdE^3Ew!sS%^!sSE_2HR!sR$_!sRE`2HB!sR$`!sR'10!u6;a3HW5!sS$ai3b3HW4!s3$bi3c3HW!#KR$ci3d3HW!#5I$di3e4HRWS!s4$ei3f2P!#Jw$fi3g2P!sL%gi3h3P!#^J$3hi3i3P!#5\%ii3j2P!t4%ji3k5!~M$!s5$ki3l4HLA!wC$3li3m4HTOP!s4$mi3n5HA!s5'ni3o4HAF!v2%oi3p5HHEA!sC%pi3q3HSW!s3$qi3r3HR!#;B$ri3s3HTT!s3$si3t5HSAF!tL%ti3u3H!tK&ui3v3HDI!s3$vi3w3HFK!s3$wi3x4Hre!~;%xi3y3HK!#43$yi3z4HK1!#@,$zi3{3HK!ul%{i3|2LZ!s2$|i3}1X!s1$}pB012Qi3~2m!vJ%~i404reg!y/$40i412L!x;$41i422s!tE$42i431L!s1$3i443ra'!s3$4i454!uH'45i461f!s1$6i472!tu%47i485entry!s5$8o").
Qed.

End Walk.
End FXG.
