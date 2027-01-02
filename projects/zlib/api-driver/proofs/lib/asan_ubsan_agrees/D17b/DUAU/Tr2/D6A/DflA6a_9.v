(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                RETARGET (   ,           ,            ): FRi and FRis carried the 11-15 image range and image-shadow
   literals; on AU they state the placed AU DeflKitF6a's forms (DKF / dkf_open / dkf_imgsh,     ), as DflA6a_1          
   DATA CHECK: no literal here comes from image contents. decscan (          , image upper bounds included) finds no other
   decimal inside either image or its shadow; the hex literals are offsets added to the deflate function (dis-compared
   EQUAL Both vs AU,                                   ); the rest are sizes (frames, stack windows, the configuration
   table's 160 bytes), deflate_state / z_stream offsets, C constants, the shadow base and bit bounds. 0 replay lines. *)
(* b4 (seat of             ): deflate() on the both image, an lz function called from the block part at the kit's level (call_lzA) and the re-anchor after it; made by                              from the ASan text. The text walks no code of its own: the only changes are deflate()'s frame (256 bytes; ASan 336) and the shadow base's two cells. The other comments are the ASan text's. *)
(* reloc14 08639082018728ea491b3a2a05edda08 *)
(*                    (ASan deflate() G4, footprint form): an lz function called from deflate()'s block part (call_lzA, over DeflBlkApiF6a.lz_contract6aF), with the callee's DKHA / DKF at the call (dkha_callA) and the re-anchor after it (unit-d       ,               ). An lz call may change build_tree's fake frame (FrameA.fake_out L), which lies outside the kit's regions Fd, so DI's BR half (anchored at the call's memory mem) cannot hold after it. The new anchor is m0 = mem with the call's bytes on fake_out (mfrA); dkha_fakeA: the kit's DKHA holds at m0 when fake_out is apart from every kit region, from their shadow and from the image (FAKEA). Kit: DflA6a_1's (               ). lz_contract6aF r3: call_lzA takes the state's window (r3's (a)) and gives (b) from FAKEA. lz_contract6aF r4: call_lzA takes W2 (at the call's ds; the input array is the call's), deflate()'s stack window's shadow (W3 on the callee's window by shrng_sub9), W4 and W5, and hands on the call's item (f). DeflStgA r2: call_lzA also gives the re-anchored memory's keep of LB outside deflate()'s frame (keep_mfrA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DflA6a_9 () := KReplay.lz_vm "#$lYI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tR,4Init9Datatypes4prod!tTn9!tT&Lz;block!tO,5stdpp9bitvector;definitions2bv00K!vF=N02!sD=8positive!sKI3I<!ubZ4D17b4DUAU3Tr25AsanW5ABase7alayout00I9!t'[Spec8AsanCtrl6a!x#Dlist00!uCv6a!x$$00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!w@G1!uC<6option00C!uEi3D6A=DeflBlkApiF6a>lz_contract6aFC56Stdlib6ZArith6BinInt1Z2lt!zF>Z!u:45Logic2eq00!sz<6modulo!s~@2!t`>e!sB<3subC8!vQZ5Hoare6ret_okC>!w?l8DflA6a_93FXG4Walk5FAKEA!xJn9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p;Trees!{Q%=trees_tab_shz!w<sPremA;relro_noneAC;!t/h9ShadowWrA7stk_shw!u0n6Segs6a8s6a_segsC!#64n;AFake_iface9afake_rng!}j=addC!#8tZ3Lib8RunConst4ATOPC!#8Ovl_top!#72{=lz_apart_fake!t5|7lz_live!#5w[8PropExec4getrK!#@PC1K!#8j64True01C!se@4BvWf!y+\2E1:SymEx2Expr2zw!}Jj5RTlsA6RATP_A!#5_yrwin!uo_8DSLayout8dsl_SIZE!#=88or00!t6`Z!t6&5zp_inC!#GWj6ZIface7arr_le!s~m!#J,/8cs_input!t,y7ds_strmC!#H$w!#3+n!#7X46FAKESZ!y1\4LibA5ExecF3rng!}0j7!#;T$A9s!s-$_of!#E4<of_nat!tGr4n!#>zp!#@/$RodA6a@!#@/$rod_clearA!xK|:!#<}$geom!~t83and!~ua7BitsLib2BR!#F^xFd!#?0<mul!~/y>ds_lit_bufsize!uPyRZ!u3y9ds_window!#5D|prev!t+}head!v:~_!xB$!t-x<ds_hash!t1$!#S19x!#Xt^!#6l+7mstepsF00!#Cgemkst!#K6t7s6a_rom!#Ie\D6S@!#FS+6_free7bs_codeC!#YD:3snd!#[~<bool!#5J`9!#EB$Tac6reg_!#CF]!uV9LZ_CLOBK!u9A2!u9_6MemRel9!s7$_outK!#_N@2!sF=prod01!ySoFrameA8fak!ti$!#Z9~k4mfrSC!#;b7no!v4=!#`?&2I!#J4xDKHA00!{H=fst!#Mg@;bv_unsigned!wbu;fk_keep!we$!{cp4ZRFo!un<6length!#7bx:cs_out_rev!{tB1!}1f5cells!#O`hp!#>-%!u,<3na!}z?!sE$1!#O9wget!uZh6p!#?Z$!srjhead!#Rlg;zsl_scalars!tkkstrm!tkh9zsl!#RV%!~am<!}i-a:zsl_outA!#fLo!#GK+6RZmisc!t&x3CST!{Zs3arr!#E0ycs_avai!w5$!v-x<region_facts!#N3<pow!{Oh=p_pending_buf!{Vh6zp!#>o~4Walk:dkha_call!#aHvF6a3DKF!#?w78eq_ind_r!#FZ+5Lists7ListDef6Forall!#y<o7FakeOk!#Bl&kA!woh8z!#c2%C4!y}&!u@%4List2In!#_/wb_addr!t%z!#U}q!#l80;lz_w!}T%s!u6v4ablkK!#[f;!#@|\!#qd/7ATOP_lo!}T~lk:shrng_sub9!u+\6Common7RunDraw:atop_rang!$#n34Znat5Nat2Z9is_nonne!#uO<>pow_po!sN'!#Ut7!#p;$!$&%<:pow!t6'!|I'9micromega9SatDivModCZ_mod!sP&!s,&!xP82eq!$,n=:comparison!tc>7!sL%eI!t`5:ZM!s1';!s\%!wP$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKi!#W+>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!wF8!st13Op203K!usA!uSG3!t\E!u#F4!wl<8B!t8&!sH6!zy-CZ!sT$Checker_sound!#Z<A1!sxA=!sx0C!zq<4find!uXE3!wYI!yB7!}X;!xTE5Psatz06!sOK2!tLN1!#Kwz4ZR6a!#YN<app!tH{5rod6a!#X|p3lzk!#oh|!#Hm,!yvI1!#=r~k8di_fakeA!#:g9x!#Z6g@!s7$_out_weaken!#@>~k:mfrS!sV%!u2f:in_franges!vB9or02!#{orshz0C!#d4w!#QG%s_amem!u,k!#KG$A8amem_rng!}G`3DS68ds6!#L:$!u{m8RtCellsA9rt_c!s0$!w}r3shz!syj6StackA8!$?]$!x{l5AUB218Ck6aStmt<ck_tabs!t1%!}J~k;ssh_anchorA!#T776!#T7$!$,h<to_nat!sF=shiftr!#Jl8Z2Nat2i!$%+=div!#HY<div_mo!sd==mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#9@4;ZifyClasses7rew_if!$1e<3max!sjB9and_morph!#Y>8iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`EappI!#l5?0!t6?@!$5B$_!z_%_eq!w,<8max_spec!#CdJ4!#E|=3Pol!$Cd-!$Tn53!t6K5!sOK7!#J~E7!#H%D5!#TV75Fals!#TW>?!~B%_div_pow!#FzN3!u/F6!u/E7!#9$rSHB!#<sq:HIGHMEM_LO!#f2~!#f2%fakeA!t6~lk9mfrS!#qu$!#G/~8af_back!uC~alk;frame_keep!vT~alk9keep_mfrA".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_5_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 256).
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
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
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
Proof using HL.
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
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
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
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
Local Abbreviation BRm := (BR s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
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
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof using HH.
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
  DI m1 m X -> AF m -> ret_ok ra' -> 0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 256 ->
  DKHA ROM m S p zp X flush ra' SP Kc 0 /\ DKF RNG Kc S SP p zp X.
Proof using HF HL HWF.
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
Proof using .
  induction F as [|[lo n] F IH]; intros x; cbn [in_frbA in_franges].
  - split; [discriminate | intros []].
  - rewrite Bool.orb_true_iff, Bool.andb_true_iff, Z.leb_le, Z.ltb_lt, IH. tauto.
Qed.

(* b on F, a elsewhere *)
Definition mfrA (F : franges) (a b : word -> option byte) : word -> option byte :=
  fun x => if in_frbA F (bv_unsigned x) then b x else a x.

Lemma mfrA_out : forall F a b x, ~ in_franges F (bv_unsigned x) -> mfrA F a b x = a x.
Proof using .
  intros F a b x H. unfold mfrA. destruct (in_frbA F (bv_unsigned x)) eqn:E; [| reflexivity].
  exfalso. apply H. apply in_frbA_iff. exact E.
Qed.

Lemma mfrA_in : forall F a b x, in_franges F (bv_unsigned x) -> mfrA F a b x = b x.
Proof using . intros F a b x H. unfold mfrA. apply in_frbA_iff in H. rewrite H. reflexivity. Qed.

Lemma mfrA_agree : forall F a b, agree_out F a (mfrA F a b).
Proof using . intros F a b x H. exact (mfrA_out F a b x H). Qed.

(* F4 (unit-d): the fake region (fake_out) without the z_stream's bytes, clamped so that it is right whether the
   z_stream sits inside the fake area or apart from it (a negative length is an empty range) *)
Definition FSA (L : ABase.alayout) : franges :=
  [(ABase.al_fake L, Z.min strm (ABase.al_fake L + AFake_iface.FAKESZ) - ABase.al_fake L);
   (Z.max (strm + zsl_SIZE) (ABase.al_fake L),
    ABase.al_fake L + AFake_iface.FAKESZ - Z.max (strm + zsl_SIZE) (ABase.al_fake L));
   (shadow_of (ABase.al_fake L), AFake_iface.FAKESZ / 8)].

Lemma FSA_sub : forall L x, in_franges (FSA L) x -> in_franges (FrameA.fake_out L) x.
Proof using . intros L x H. unfold FSA, FrameA.fake_out in *. cbn [in_franges] in *. lia. Qed.

Lemma FSA_fake : forall L x, in_franges (FrameA.fake_out L) x -> ~ (strm <= x < strm + zsl_SIZE) -> in_franges (FSA L) x.
Proof using . intros L x H N. unfold FSA, FrameA.fake_out in *. cbn [in_franges] in *. lia. Qed.

Lemma FSA_strm : forall L x, strm <= x < strm + zsl_SIZE -> amem_rng strm zsl_SIZE -> amem_rng (ABase.al_fake L) AFake_iface.FAKESZ ->
  ~ in_franges (FSA L) x.
Proof using .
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
Proof using . intros L a b x H. unfold mfrS. apply mfrA_in. cbn [in_franges]. lia. Qed.

Lemma mfrS_out : forall L a b x, ~ (strm <= bv_unsigned x < strm + zsl_SIZE) ->
  mfrS L a b x = mfrA (FrameA.fake_out L) a b x.
Proof using . intros L a b x H. unfold mfrS. apply mfrA_out. cbn [in_franges]. lia. Qed.

Lemma mfrS_agree : forall L a b, agree_out (FrameA.fake_out L) a (mfrS L a b).
Proof using .
  intros L a b x H. destruct (Z_lt_le_dec (bv_unsigned x) strm) as [Lt|Ge].
  - rewrite mfrS_out by lia. exact (mfrA_out _ a b x H).
  - destruct (Z_lt_le_dec (bv_unsigned x) (strm + zsl_SIZE)) as [Lt2|Ge2].
    + exact (mfrS_strm L a b x (conj Ge Lt2)).
    + rewrite mfrS_out by lia. exact (mfrA_out _ a b x H).
Qed.

Lemma in_franges_appD : forall (F G : franges) x, in_franges (F ++ G) x <-> in_franges F x \/ in_franges G x.
Proof using . induction F as [|[lo n] F IH]; intros G x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto. Qed.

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
Proof using .
  intros L LB a n (FA & F8 & FI & _) Ha Hap y Hy Hin. unfold FrameA.fake_out in Hin. cbn [in_franges] in Hin.
  unfold shadow_of in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
  unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  clear - Hy Hin FA F8 Ha Hap. Z.div_mod_to_equations. lia.
Qed.

(* ... and its shadow too *)
Lemma fake_disj_shA : forall L LB P len, FAKEA L LB -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof using .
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
Proof using .
  intros m m' R n (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) G.
  split; [exact Ha|]. exists RLO, RHI. do 5 (split; [assumption|]).
  unfold ShadowWrA.shw, Mem.wr_at in *. destruct H5 as (Wh0 & Wh1 & Wh). split; [exact Wh0|]. split; [exact Wh1|].
  intros i Hi. exact (ShadowKitA.wmono_grow s6a_segs m m' G _ (Wh i Hi)).
Qed.

Lemma disj_subA : forall F a n a' n', disj_franges F a n -> a <= a' -> a' + n' <= a + n -> disj_franges F a' n'.
Proof using . intros F a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

(** * The nine regions apart from fake_out, with their shadow *)
Lemma fake_regsA : forall L LB, FAKEA L LB ->
  disj_franges (FrameA.fake_out L) (sp - K) K /\ disj_franges (FrameA.fake_out L) S ds6_SIZE
  /\ disj_franges (FrameA.fake_out L) W (2 * ws) /\ disj_franges (FrameA.fake_out L) PV (2 * ws)
  /\ disj_franges (FrameA.fake_out L) HD (2 * hs) /\ disj_franges (FrameA.fake_out L) PB PBL
  /\ disj_franges (FrameA.fake_out L) OUTB (OLEN0 + AV0)
  /\ disj_franges (FrameA.fake_out L) INP (arr_len (cs_input (ds_strm ds))).
Proof using HL.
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
Proof using .
  intros L LB HFK a e. pose proof HFK as (_ & _ & _ & FR9 & _). unfold DeflBlkApiF6a.zr_regions_ns in FR9.
  repeat match type of FR9 with Forall _ (_ :: _) => apply Forall_cons_iff in FR9; destruct FR9 as [? FR9] end.
  cbn [fst snd] in *. subst a e. repeat split; assumption.
Qed.

(* a sub-range of a LowMem / HighMem range *)
Lemma amem_subD : forall a n a' n', amem_rng a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> amem_rng a' n'.
Proof using . unfold amem_rng. intros. lia. Qed.

(* fake_disj_shA from the range's band *)
Lemma fk_shD : forall L LB P len, FAKEA L LB -> amem_rng P len -> 0 < len ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof using .
  intros L LB P len HFK Ha Hl Hap.
  eapply fake_disj_shA; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia | exact Hl | unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia | exact Hap].
Qed.

(* the image is apart from fake_out *)
Lemma fake_noimgA : forall L LB x, FAKEA L LB -> in_franges (FrameA.fake_out L) x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof using .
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
Proof using HWF.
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
Proof using HL HWF.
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
  FAKEA L LB -> DI m1 m X -> 0 < Kc -> Kc <= K - 256 ->
  ZR6a m' S p zp X' -> rod6a m' -> ROM m' -> (forall x, m x <> None -> m' x <> None) -> lzk X X' ->
  agree_out (ZRFo Kc S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X')))) ++ FrameA.fake_out L) m m' ->
  agree_out (FrameA.fake_out L) mem (mfrS L mem m')
  /\ (forall x, mem x <> None -> mfrS L mem m' x <> None)
  /\ rod6a (mfrS L mem m')
  /\ DeflKit6a.DI ROM (mfrS L mem m') S p zp ds sp K FR (mfrS L m1 m') m' X'.
Proof using HL.
  intros L LB Kc m1 m m' X X' HFK HDI HK0 HKc HZ' Hrod' HROM' Hgr Hk Hag.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK'. unfold DEFL_FR6a in HFK'.
  destruct Hk as (Kws & Khs & Klbs & Kwl & Kpl & Khl & Kbl & Kin & Kout & Kao & Kol).
  rewrite Ews in Kws, Kwl, Kpl. rewrite Ehs in Khs, Khl. rewrite Elbs in Klbs, Kbl. rewrite Ein in Kin.
  rewrite Eout in Kout.
  pose proof (zrh_rod _ _ _ _ _ _ _ HL) as Hrod0.
  set (olen' := Z.of_nat (length (cs_out_rev (ds_strm X')))) in *.
  assert (HFd : forall x, in_franges (ZRFo Kc S SP p zp X olen') x -> in_franges (DeflKit6a.Fd S p zp ds sp K) x).
  { intros x Hx. unfold ZRFo, DeflKit6a.Fd, ZRF in *. rewrite Ews, Ehs, Elbs in Hx. cbn [in_franges] in *. lia. }
  assert (HFo : forall x, in_franges (ZRFo Kc S SP p zp X olen') x -> in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X')) x).
  { intros x Hx. unfold ZRFo, DeflKit6a.GDo, DEFL_FR6a in *. rewrite Ews, Ehs, Elbs in Hx. subst olen'.
    cbn [in_franges] in *. lia. }
  assert (HGm : forall x, in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X)) x ->
                          in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X')) x).
  { intros x Hx. unfold DeflKit6a.GDo in *. cbn [in_franges] in *. lia. }
  assert (NOT : forall x : word, ~ in_franges (ZRFo Kc S SP p zp X olen') (bv_unsigned x) ->
                  in_frbA (FrameA.fake_out L) (bv_unsigned x) = false -> m' x = m x).
  { intros x H1 H2. apply Hag. intros Hin. apply in_franges_appD in Hin as [Hin|Hin]; [exact (H1 Hin)|].
    apply in_frbA_iff in Hin. rewrite Hin in H2. discriminate. }
  assert (G1 : forall x, mfrS L mem m' x <> None -> m' x <> None).
  { intros x Hx. unfold mfrS, mfrA in Hx. destruct (in_frbA [(strm, zsl_SIZE)] _); [apply Hgr, HGR0, Hx|].
    destruct (in_frbA _ _); [exact Hx | apply Hgr, HGR0, Hx]. }
  split; [apply mfrS_agree|].
  split; [intros x Hx; unfold mfrS, mfrA; destruct (in_frbA [(strm, zsl_SIZE)] _); [exact Hx|];
          destruct (in_frbA _ _); [apply Hgr, HGR0, Hx | exact Hx]|].
  split.
  { unfold rod6a, trees_rod_clear6a, trees_rod_clear, rom_clear in *.
    destruct Hrod0 as [R1 R2]. destruct Hrod' as [R1' R2'].
    split; intros x Hx; unfold mfrS, mfrA.
    - destruct (in_frbA [(strm, zsl_SIZE)] (bv_unsigned x)); [apply R1; exact Hx|].
      destruct (in_frbA (FrameA.fake_out L) (bv_unsigned x)); [apply R1' | apply R1]; exact Hx.
    - destruct (in_frbA [(strm, zsl_SIZE)] (bv_unsigned x)); [apply R2; exact Hx|].
      destruct (in_frbA (FrameA.fake_out L) (bv_unsigned x)); [apply R2' | apply R2]; exact Hx. }
  pose proof HZ' as (Zsc' & Zar' & Ztl' & ZwA' & ZpA' & ZhA' & ZbA' & Zzs' & Zzi' & Zzo').
  unfold ds6a_windowA, ds6a_prevA, ds6a_headA, ds6a_pendA in ZwA', ZpA', ZhA', ZbA'. rewrite Kbl in ZbA'.
  unfold DeflKit6a.DI. split; [|split].
  - unfold BR. split; [exact Zsc'|]. split; [exact Zar'|]. split; [exact Ztl'|]. split; [exact ZbA'|].
    split; [exact Kbl|].
    split.
    { intros x Hx.
      rewrite mfrS_out by (intros HSt; apply Hx; unfold DeflKit6a.Fd, ZRF; cbn [in_franges]; lia).
      unfold mfrA. destruct (in_frbA (FrameA.fake_out L) (bv_unsigned x)) eqn:E; [reflexivity|].
      rewrite (NOT x (fun Hin => Hx (HFd _ Hin)) E). exact (HagF x Hx). }
    split; [intros x Hx; apply Hgr; apply MS; exact Hx|]. split; [intros x Hx; apply Hgr; apply MP; exact Hx|].
    exact G1.
  - unfold DeflKit6a.RZ. split; [exact ZwA'|]. split; [exact ZpA'|]. split; [exact ZhA'|].
    split; [exact Zzs'|]. split; [exact Zzi'|]. split; [exact Zzo'|].
    split.
    + unfold DeflKit6a.RZmisc. split; [exact Hrod'|]. split; [exact HROM'|].
      split.
      { intros x Hx.
        rewrite mfrS_out by (intros HSt; apply Hx; unfold DeflKit6a.GDo; cbn [in_franges]; lia).
        unfold mfrA. destruct (in_frbA (FrameA.fake_out L) (bv_unsigned x)) eqn:E; [reflexivity|].
        rewrite (NOT x (fun Hin => Hx (HFo _ Hin)) E). exact (HAG x (fun Hin => Hx (HGm _ Hin))). }
      split; [intros x Hx; apply Hgr; apply MF; exact Hx | exact G1].
    + unfold DeflKit6a.CST. subst olen'. split; [exact Kwl|]. split; [exact Kpl|]. split; [exact Khl|].
      split; [rewrite Kin; reflexivity|]. split; [exact Kout|]. split; [exact Kao | lia].
  - split; [exact Kws|]. split; [exact Khs | exact Klbs].
Qed.

Lemma disj_appD : forall F G a n, disj_franges F a n -> disj_franges G a n -> disj_franges (F ++ G) a n.
Proof using . intros F G a n D1 D2 x Hx Hin. apply in_franges_appD in Hin as [Hin|Hin]; [exact (D1 x Hx Hin) | exact (D2 x Hx Hin)]. Qed.

(* the callee's write set lies in LowMem / HighMem *)
Lemma zrfo_nogapA : forall Kc X olen', 0 < Kc -> Kc <= K - 256 -> 0 <= olen' <= OLEN0 + AV0 ->
  ds_w_size X = ws -> ds_hash_size X = hs -> ds_lit_bufsize X = lbs ->
  forall x, in_franges (ZRFo Kc S SP p zp X olen') x -> x < SHB \/ HIGHMEM_LO <= x.
Proof using HA.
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
  0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 256 -> 0 <= olen' <= OLEN0 + AV0 ->
  agree_out (ZRFo Kc S SP p zp X olen' ++ FrameA.fake_out L) m m' ->
  AF m'.
Proof using HA.
  intros L LB Kc m m' X olen' HFK HAF HAF' Ews Ehs Elbs Ein Eout HK0 HK16 HKc Ho Hag.
  pose proof HAF as (_ & _ & _ & _ & _ & _ & _ & _ & H8 & _).
  pose proof HAF' as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  rewrite Ews in B3, B4, B12. rewrite Ehs in B5. rewrite Elbs in B6, B13. rewrite Eout in B8, B14. rewrite Ein in B11, B15.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA) as (Hs16 & HKK16 & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFR. unfold DEFL_FR6a in HFR. unfold HIGHMEM_LO in HHI.
  pose proof (fake_apartA L LB HFK) as (F0 & _). cbv zeta in F0.
  unfold AF6a. do 8 (split; [assumption|]). split; [| repeat (split; [assumption|]); assumption].
  unfold StackA.stk_shz0, DEFL_FR6a in *. replace (sp - 256 - (K - 256)) with (sp - K) by lia.
  replace (SP - 0 - (Kc - 0)) with (sp - 256 - Kc) in B9 by lia. replace (Kc - 0) with Kc in B9 by lia.
  replace (sp - 256 - (K - 256)) with (sp - K) in H8 by lia.
  destruct (Z.eq_dec Kc (K - 256)) as [EK|NK].
  - replace (sp - 256 - Kc) with (sp - K) in B9 by lia. rewrite <- EK. exact B9.
  - assert (HZ1 : shz0 s6a_segs m (sp - K) (K - 256 - Kc))
      by (eapply DeflKitA6a.shz0_sub; [exact H8 | lia | lia | lia | lia]).
    assert (HZ1' : shz0 s6a_segs m' (sp - K) (K - 256 - Kc)).
    { eapply shz0_agree; [exact Hag | | exact HZ1]. apply disj_appD.
      - apply DeflKitA6a.nogap_apart_shadow; [exact (zrfo_nogapA Kc X olen' HK0 HKc Ho Ews Ehs Elbs) | lia | lia | lia].
      - eapply fake_disj_shA; [exact HFK | lia | lia | lia | lia]. }
    replace (K - 256) with ((K - 256 - Kc) + Kc) by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | clear - Hs16 HKK16; Z.div_mod_to_equations; lia
                               | replace (sp - K + (K - 256 - Kc)) with (sp - 256 - Kc) by lia;
                                 clear - Hs16 HK16; Z.div_mod_to_equations; lia
                               | lia | exact HZ1'
                               | replace (sp - K + (K - 256 - Kc)) with (sp - 256 - Kc) by lia; exact B9].
Qed.

(** * deflate()'s frame [SP, sp) is not in the callee's write set *)
Lemma frame_keepA : forall L LB Kc m m' X olen',
  FAKEA L LB -> 0 < Kc -> Kc <= K - 256 -> 0 <= olen' <= OLEN0 + AV0 ->
  ds_w_size X = ws -> ds_hash_size X = hs -> ds_lit_bufsize X = lbs ->
  agree_out (ZRFo Kc S SP p zp X olen' ++ FrameA.fake_out L) m m' ->
  forall x : word, SP <= bv_unsigned x < sp -> m' x = m x.
Proof using HL.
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
  FAKEA L LB -> DI m1 m X -> 0 < Kc -> Kc <= K - 256 -> 0 <= olen' <= OLEN0 + AV0 ->
  FrameA.fk_keep_out (ZRFo Kc S SP p zp X olen') LB m m' ->
  FrameA.fk_keep_out [(SP, 256)] LB m1 (mfrS L m1 m').
Proof using HL.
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
  assert (FR352 : DEFL_FR6a = 256) by reflexivity.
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
Proof using .
  intros RNG0 a K0 a' K' H H0 H1 H2 H3. eapply rng_sub; [exact H | ..]; unfold shadow_of, nshz;
    rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia);
    Z.div_mod_to_equations; lia.
Qed.

(** * The lz call: the contract at the call, then the re-anchor *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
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
Proof using .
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
  0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 256 -> ret_ok ra' ->
  FAKEA L LB -> DI m1 m X -> AF m -> SAFE X flush ->
  TreesApiF6a.trees_tab_shz m -> DeflPremA.relro_noneA m -> ShadowWrA.stk_shw s6a_segs m SP Kc ->
  AHEAPa L RNG st LB m -> AFake_iface.afake_rng L RNG ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L ->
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
    /\ agree_out ((SP, 256) :: FrameA.fake_out L) m1 (mfrS L m1 m')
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
    /\ FrameA.fk_keep_out [(SP, 256)] LB m1 (mfrS L m1 m').
Proof using FREL HF HL HWF SMALLOC.
  ltac2:(KReplay.run1z (kr_t_DflA6a_9 ()) [] "#4O&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g0000S10Q10g000NS11!s1%24S12Q11g002TS13O2pB1000!s+%Q!sM$p-0!s;/g0045S14g004XS15g0056S16Q!s%1g005[S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g006@g007]g008mS1?g009MS1@O1g00:iQ!t6$;US1A!t,$!s}&BO1S1CQ1>O2S1DQ!so$<:Q14Q15Q19!sK%EO1S1F!u3%S1GQ1G!ug%<\p,2fxp,2rcp,6AHEAPap,3ROMf;f:f9f8O8g00>DS1Hg00>`S1If;O2g00?>S1J!va%?XS1Kf<g00@8S1LQ!uX%MO2Q1IO3g00@VS1Nf=g00A2S1Op,1KQ1L!vG'<!ts%PO1S1QO2!t+$AOf;!uo$BUf;f9!s:$D8S1R!tl%p,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00EPS1Sf8f7f6O<g00FnS1T!sY>Q1Sf8O8f@f8p,5flush!tE$HIf:!tY$In!tb&KOg00LhS1Uf<Q1O!sh$Q1QO2S1VfEO4!vi+fBp,3RNGfAf@f=O5g00NCfC!s;%O2Q1Ng00OfS1WQ1Wg00PCS1X!wT$O1!v?-!s%%PO1!s$%S1YO1S1ZO2p,1KO2!tN$!st$!s0$g00QNS1[fEO1!u7$RhS1\fFfD!us5O6g00TOS1]!tD$fE!sI7Q1J!yn%V0S1^fEg00W7S1_Q1C!ts$!{@$`g00WZS1ag00X6S1b!sD$`O2dO3!tT$XYS1cg00YcO1O3!sz%Q1^fFQ!sp,6Q!{6%dO1S1eQ1aQ!sn&e!sn$S1fO2Q1cp,1S!sk1G!sk-A!sk&gO1S1h!sk-h!t[&!sh$!xO&!sl0H!tY1!|p&i!si-i!tV&j!sl$Q1VO1S1k!sj/I!sj-7O1!sb-!s7%!tR&fM!|#$[7S1lfHp,1Sg00\RS1m!s>$]`S1nQ1N!y,%^:S1o!wX$!z=$_ES1p!}0%`]S1qg00b<S1r!wu%!u&$sO2S1tO2S1ug00cZS1vfNO1!y;$Q1WQ!s5%g00e5S1wO2Q!t-+!}6&fUS1x!zf%g00g]S1y!{P'!z3%S1z!sg$i6S1{g00iVS1|Q1z!sD%O1!u=$jjfK!sL$lR!yv%QO2fEQ!}|LQ1SfNfMfL!}w$n6S1}g00nQS1~Q1U!|04!s%%A!s/-!s%5!sA+!xL%20O1S2!s0$2!|n'!|t&23!s71!s;%4!tD:!s{$23O1S25!s\56!tz<!sT77g00oX!v6>O6S28!v\1g0110S29g011MS2:!x{&!}9$S2;fNfMO;Q1}g0132S2<!wHNOfNg014JS2=fMO1g015jS2>!s2&7HS2?fMO1Q1rfMO1O?Q1}Q!#8i%18fS2@!sD$2@!z^'3!sG/:FS2A!sG%A!sG-JQ10Q2:!s?%!uC'O3O2!z^%1;iS2BQ1DQ1DQ2BQ!#:r%}g01<CS2CQ1U!z{'1=QS2Dp,2fxfSQ1cf[O1fQg01>XS2EO5Q!sC'1fWf0Q2EO5O4!tp'!~1$1!~1'eQ1aO3S2FO2S2GQ1cg01@2S2Hg01AHS2IQ11Q13fYfP!#98+S2JO!y`%3!s|9i!s|&KO2Q1kO3S2L!sO$4Q1CO1S2MQ1Jg01AeS2Ng01BEf0g01CR!u~$DhO3S2O!s},3f1O2S2PQ1^fUf1O2O3!#>6$i201rpB1120!vG%EHS2Qg01FUS2RQ12Q10Q10O2S2Sg01G5S2T!s9%Q1VQ1QO4S2Ug01GUS2VfVO1O3fRg01I0S2WfVfRf0O3S2X!u]%2QQ!sL%!yx%Q2WfV!s1%!sM%Y!v+&>g01JRS2Z!u8$F!sI+1g01JkS2[Q1EO1S2\O!|i$]Q!sP'Q2WfX!sU&2f1O4Q!sJ%!uc'11x!uc$1!uc%KMS2^!{Z%Q2Y!{W7!wv%p,2ra!{d/!|C$!#4`'!sb:!sU,Q2X!we$LjS2_!x}%Q2JO3S2`O<!sp$!#?iB0O8S2aQ1}!#?++V!#?+%UfTf0O5!vW%!s+$NQ1Vg01MGQ1=f!x&$bO2Q1HQ2b!#>T%O2S2c!vQ%!vF$1fSf!zK$!#FO'!vB+N1S2dg01OOS2efZp,1SQ1V!ty+fPQ1{g01PbS2f!}s%QBS2gQ1rQ2`!{H$2O1O7fTfQf0O4Q2dQ2RQ2SQ!yN$RcS2hQ2SO1S2iO3S2jfTfRQ2XO4!~4%!s$7i222m'pB012!s4$31R!s3$3O2f0Q!#8T$24Q26Q27Q!#5i2Q2;fPfO!x0%!#5HORfQQ2=fPO1Q2>!s,%?!s,$1rfP!#59/Q2@!sF%!#545Q2A!sB%!#5/6P!#5/6!twTSfRQ2=fQ!tw%!s,$?!s,$1rfQ!tw4Q!tw>Q!tw;Q!tw5Q!#6y6Q!#6t,!#6R'WQ1cf_O1fUQ!#6j1[!#6j52GQ1cQ2HQ!#6H']fT!#6H-k!#6H-!#5}$2MQ!#5U'!#5L$Y!#5L-!#5G'Q2Q!zL+Q2VfZO1O3fVQ2WfZfV!#4C$l!#4j-Z!#4j-Z!#4j-m!#4j&Q!#4>1\!#4>;!|u+Q!#44+m!#44]!y-BQ2lf0Q!#4/+kO3S2n!#4/$!#3b1Z!#3b%YfX!#3b,!#391W!#397!~?$ef^!#3/3TQ1{Q2f!yW$!~}%n!~}-XfU!~}+jfXfVQ2l!~b?!~\'!~W-!|2PUfTQ2=fS!|2%!s,$?!s,$1rfS!|24T!|2>T!|2;T!|26!s{/U!s{>U!s{;U!s{3!},M[Q1cfcO1fY!},3_!},HafX!},/o!},G]!},H^!},$ZQ2Wf^fZ!|^%p!},/^!},/^!},/q!},;`!},Pq!},^q!},Cp!},0oO3S2r!},8^!},&]f\!},=[!},?b!},4X!},4r!},-\fY!},-\fZQ2p!},R!{6+W!{6>X!{6;X!{64!s]/Y!s];Y!s]1!{kM_Q1cfgO1f]!{k3c!{kHef\!{k/s!{kGa!{kHb!{k$^Q2Wfbf^!{D%t!{k/b!{k/b!{k/u!{k;d!{kPu!{k^u!{kCt!{k0sO3S2v!{k8b!{k&af`!{k=_!{k?f!{k4\!{k4v!{k-`f]!{k-`f^Q2t!{kYAf[!zp;\!zp1f9!#:NP_f^Q2=f]!#:N$!s,$?!s,$1rf]!#:N%g01SCS2wQ1Uf_g01TLS2xp,1p!#an%7O1g01UZS2yg01V9S2zO1Q1p!tp$=f^!#aP$1VXS2{!s:/O7!vz$!s~+X0S2|!s~'iQ2y!s%$z!#WM$}!sw'>!sc%Q!sr&>!sr9Y<S2~!sr-!se+?!se1?!se-g01ZHS30!sj'[YS31!sj%!v\&1SQ1r!sX$6!sV%\eS32!sV$!sH$!sD'4!sD%^4S33!sA23!sA%_WS34!wnN`f_!sh'<g01a3S35!sL$!vl&!v#&!uG&!sQ'5!yu/!#4{LdQ1cflO1fb!#4{2h!#4{Gjfa!#4{,36!#4{Ff!#4{Gg!{J$cQ2Wfgfcf0O3S37!#4{-g!#4{-g!#4{,38!#4{:i!#4{N38!#4{\!sb9!#4{,37!#4{-36O3S39!#4{7g!#4{%ffe!#4{<d!#4{>k!#4{3a!#4{239!#4{,efb!#4{,efcQ37!#GoR!}T$aQ!#3C2!~E'!#39+`!}Y/!s5&!~@/bQ!#3//!~z-a!~z1a!s`6!~u:!s`0?!s`/!~p%bQ!~k8a!~k&Q!~f%b!~K+a!~f&Q33!s<2!zF$!~\Pcfb!sc'<Q!~W-a!~W%!s,$!u%$!sL'!~W1!ut+c!vV<b!vV1b!vV3c!vV<!s`0?!s`/!vV%c!vV9b!vV1c!v@+b!vV-!s<1!vVUdfc!sc'!vV0b!vV%!s,$!u%$!sL'!vV-!#6,LhQ1cfpO1ff!#6,2l!#6,Gnfe!#6,-:!#6,Fj!#6,GkO1O3fgQ2Wfkfg!#5^$;!#6,-k!#6,-k!#6,-<!#6,:m!#6,O<!#6,]<!#6,B;!#6,/:O3S3=!#6,7k!#6,%jfi!#6,<h!#6,>o!#6,3e!#6,3=!#6,,iff!#6,,ifgQ3;!#6,We!}i<d!}i1d!}i3f!}i<e!}i1e!}i3f!}i9e!}i1f!}S+e!}i-!s<1!}iUgff!sc'!}i0e!}i%!s,$!u%$!sL'!}i/!ur+g!ur<f!ur1f!ur3g!ur9f!ur1g!u\+f!ur-!s<1!urUhfg!sc'!ur0f!ur%!s,$!u%$!sL'!ur+!#4[LlQ1cftO1fj!#4[2p!#4[Grfi!#4[->!#4[Fn!#4[GoO1O3fkQ2Wfofk!#44$?!#4[-o!#4[-o!#4[-@!#4[:q!#4[O@!#4[]@!#4[B?!#4[/>O3S3A!#4[7o!#4[%nfm!#4[<l!#4[>s!#4[3i!#4[3A!#4[,mfj!#4[,mfkQ3?!#4[Wi!},<h!},1h!},3j!},9i!},1j!|o+i!},-!s<1!},Ukfj!sc'!},0i!},%!s,$?!s,$!sL&!},,!u6+k!u69j!u61k!tx+j!u6-!s<1!u6Ulfk!sc'!u60j!u6%!s,$?!s,$!sL&!u6&!#3;LpQ1cfxO1fn!#3;2t!#3;Gvfm!#3;-B!#3;Fr!#3;G!#XC$oQ2Wfsfo!~l%C!#3;-s!#3;-s!#3;-D!#3;:u!#3;OD!#3;]D!#3;BC!#3;/BO3S3E!#3;7s!#3;%rfq!#3;<p!#3;>w!#3;3m!#3;3E!#3;,qfn!#3;,qfoQ3C!#3;Q!|I%m!|I9l!|I1n!|3+m!|I-!s<1!|IUofn!sc'!|I0m!|I%!s,$?!s,$!sL&5!~W-!tf$o!tP+n!tf-!s<1!tfUpfo!sc'!tf0n!tf%!s,$?!s,$!sL&5!~/QtQ1cf|O1fr!~/3x!~/Hzfq!~//F!~/Gv!~/Hw!~/$sQ2Wfwfs!}`%G!~//w!~//w!~//H!~/;y!~/PH!~/^H!~/CG!~/0FO3S3I!~/8w!~/&vfu!~/=t!~/?{!~/4q!~/4I!~/-ufr!~/-ufsQ3G!~/S!{y$q!{c+p!{y-r!s<+q!{yXsfr!sc'!{y0q!{y%!s,$?!s,$!sL&5!}_+3fs!tK+r!tKXtfs!sc'!tK0r!tK%!s,$?!s,$!sL&5!}DOxQ1cp+01AO1fv!}G3|!}GH~fu!}G/J!}GGz!}GH{!}G$wQ2Wf{fw!|x%K!}G/{!}G/{!}G/L!}G;}!}GPL!}G^L!}GCK!}G0JO3S3M!}G8{!}G&zfy!}G=x!}G>p+01@!}J4u!}J4M!}J-yfv!}J-yfwQ3K!}JS3fu!{d+t!{dXwfvQ1rfu!{d3u!{d%!s,$?!s,$!sL&5!}/&!t3OxfwQ1rfv!t33v!t3%!s,$?!s,$!sL&5!|oM|!|o&EO1fz!|o2!}/$!|rGp+01Cfy!|u/N!|uG~!|uG!y3$!|x${Q2W!s4$f{!|T%O!|{-!sM&!|~+!yj&!}%,P!}%:p+01B!}+PP!}+^P!}+CO!}+0NO3S3Q!}+7!uV'RNGf~f}!}/=|!}/BD!}/4y!}/4Q!}/-}fz!}/-}f{Q3O!}/S!{dOzfyQ1rfx!{d3y!{d%!s,$?!s,$1rfy!{d$!zh&0!#pE+z!#Sk$9Q1i!$/X,2S3R!y+&!sU/>!sU'!$0%6!#Tf'!sJ&A!sJ2g01bLS3SQ1qQ1r!sL$1Q1s!si0W!w#2!sL%O2O1S3Tg01c`S3U!s>+S3VO2!s[5!tF'!u=$WO1S3XQ!s\$!s?+S3YO2S3Z!tJ&NQ1IQ!sr%NQ3XQ3T!wm/!#39K!~t$!#3<%IO1f~!#3<5E!#3<JGf}!#3<-[!#3<E!#3s$!#3?ID!{a$+01@!~H&D!#3G$!~p$\!#3E1D!#3E1D!#3E-]!#3E=F!#3EO]!#3E]]!#3EB\!#3E/[O3S3^!#3E:D!xG%!vo$p+01B!#3K;!xb$!#3NAH!#3N3}!#3N3^!#3N+!t?%~!#3Q+!s7$!wq%3\!$2'W!~L+|!}Q$!~::}!~:F}!~:9Q!~5+}!~5H}!~5,_!}R%!s9%S3`O2Q!}O2`!}O,_!ue/!u96~!u9F~!u9C~!u9H~!u9,a!u9&!s9$S3b!u95b!u9,a!u7-!#3`NE!#3`%M!z3%C!#3c5I!#3cJK!yi%!#3f,c!#3fIG!#3fJH!#3f&D!~i&H!s3$!#39$d!#3f1H!#3f1H!#3f-e!#3f=J!#3fOe!#3f]e!#3fBd!#3f/cO3S3f!#3f:H!#3f+!s'$F!#3f?E!#3fAL!#3f2!xL$!#3i3f!#3i0Fp+01C!#3l0!s:$DQ3d!#3l^>p!#QM$!}?C!tt$!}BB!sJ'!}ED!sO+!}H%g!#>/%!s<'S3h!}K5h!}K,g!}K-!tw8C!twFC!twKC!tw,i!tw,!s<$S3j!tw5j!tw,iO!#3BVI!#3B%Q!yg%G!#3B5M!#3BJO!y?%!#3B,k!#3BIK!#3BJL!#3B&H!~E&L!s3$!~m%l!#3B1L!#3B1L!#3B-m!#3B=N!#3BOm!#3B]!#I?AQ3!$]c/3kO3S3n!#3B:L!#3B+Kp+01J!#3B?I!#3BAP!#3B6F!#3B3n!#3B0Jp+01G!#3B0!s:$HQ3l!#3B^!|z$E!|zFF!|zKF!|z,o!|z,!s<$S3p!|z5p!|z,oO!~q1!tN/G!tNKG!tN,q!tN,!s<$S3r!tN5r!tN,qO!~HUM!~H&U!xm%K!~H6Q!~HKS!xE%!~H-s!~HJO!~HKP!~H'L!}K&P!s3$!}s%t!~H2P!~H2P!~H/u!~H>R!~HP!$V9]3!$V9B3!$V9/3sO3S3v!~H;P!~H,Op+01N!~H@M!~HBT!~H7J!~H4v!~H1Np+01K!~H1!s:$LQ3!$VWU!|Q/I!|QKJ!|Q,w!|Q,!s<$S3x!|Q5x!|Q,w!}w0!t/;K!t/,y!t/,!s<$S3z!t/5z!t/,y!}XTQ!}X&Y!w}%O!}X6U!}XK!#:f&!}X,{!}XJS!}XKT!}X'P!|[&T!s3$!}'%|!}X2T!}X2T!}X/}!}X>V!}XP}!}X^}!}XC|!}X0{O3S3~!}X;T!}X,Sp+01R!}X@Q!}XBX!}X7N!}X4~!}X1Rp+01O!}X1!s:$PQ3|!#<zX!|27!#mx'!|/,!s9&!|+3!sE'N!sE&!|8%!sx5N!u>+!}X'!sf1O!sfBO!sf,!}7PU!}7&]!w\%S!}76Y!}7K[!w4%!}7,40!}7JW!}7KX!}7'T!|:&X!s3$!|b$41!}72X!}72X!}7-42!}7>Z!}7O42!}7]!sb9!}7-41!}7/4!u0$3!}7;X!}7,!#3N$!}7@U!}7B\!}77R!}7343!}71!w?$S!}71!#5d$Q41!}7S!{i1Q!{iBR!{i,g01eCp!#mSA!wi:p,2HH!w%%!}=$p,1K!sF$O!%MJ,1feS44Q1i!%Jb&!s%/!%DZ$45O1S46O1S47O1S48O1S49O2S4:O2S4;O2S4!t4,Q1Ip,1SO2S4=!s5$W!wE%!%D61A!s+1gO1S4>!un$!s$12Q4:!#3P'}Q1HQ1I!$a,'O!%IN&!$a>'3RO2S4?!s[2!wE$!$R[&O2S4@!s^'|!s^0A!s^8~!s^,B!s^'!$Er&!#pp%!#LC'2S4CO2S4D!sp6g01gBS4E!su,F!su&!s:'Q2!vk$G!tU7!$:x&O2S4H!s^&!s:'!v|3!wx%IO1S4!#BD$1S4KO2S4L!te9hUS4M!yh$!t-%N!tf'!s;'Q3ZO2S4O!se/!td$!%MV,!wb$u!sH&!s$1S4P!s[%4<Q4P!#7}OZ!#7}%b!~J%X!#7}5^!#7}J`!#3W$!#7},Q!#7}I\!#7}J]!#7}&Y!#7$%]!s3$!#7P$R!#7}1]!#7}1]!#7}-S!#7}=_!#7}OS!#7}]S!#7}BR!#7}/QO3S4T!#7}:]!#7}+\p+01[!#7}?Z!#7}Aa!#7}6!#@r2Q4T!#7}0[p+01X!#7}0!s:$YQ4R!#7}Q!{4$g01i!uT$Z!sl$p!#=a&_p+01bp+01Qp!#R`&Sp!#9;&Up+01T!w4%!wp'!sf%!w60!#;R$!wr&+01_Q!se%bQ1IO;g01kIS4U!vu,b!v27XO7!}4%!t7/Z!t74Y!t7/`!t7&c!t7$Q!t2/c!t27YO7!~5P_!~5&g!xZ%]!~56c!~5K!#={&!~5,V!~5Ja!~5Kb!~5'^!}8&!xG$!%/%$4W!~52b!~52!%//-4X!~5>!%/2O4X!~5^X!~5CW!~50VO3S4Y!~5;b!y2,!s6$`!~5@_!~5Bf!yu7!%/D34Y!~51`p+01]!~51!s:$^Q4W!$\oR!|5-\!|54[!|5/b!|5&e!|55!u>9O7g01lcS4Z!uB$!#pW&Q10!%'S$mAS4[!z9$SQ!%d8&!wO$0Q10!yX%\!{c$!s6,]O2Q1v!tT$!#AH,!s8+Q1wO2S4^Q4\!uf+0S4_!{I'!%X;%!t|%mO4S4`!sA2!#B<+29Q1if0O2S4aO4S4b!sP4!#B-&!sF%c!sF4!#An3+01!%/]$4!sR3!#AK+9Q2:!sO&Q1`!sR8!#@7'!#RD7!$&e'!#HR+!s9'4Q2iO3S4dO3S4eO3!s$'g01m!~C$d!xV%!t9+!#BR&g01o>S4fO4S4gO3S4hO2i241z!w$$4Q!xP&A!xP0Q!xK%!wD+!w2>3RO4S4i!w$<!sF%j!w$<!wH%kQ!uK/Q4h!xp&!tn+:!tnI!tW+!t@?CO4S4l!x6>f0!x-&S4mQ4d!tg,!ti73Z!tbT!tK?;O4S4n!yO<!#3A$!xy$o!tf:p+01L!yw9]!yw5!s9&f?O6!z}&]O1foO6!{\&]O1fpO6Q2@!s4'tO6Q!#AO$cp!#@n&!#3D/]O6S4peQ4p!v5,!#3-%J!uC$]Q1IO3S4qQ2BQ1@!s%$}g020LS4rQ1@f0!{8$!#Zv&g020cS4sf0O1!#3k+1O3S4t!#3O'4t!#3v+!%F=%WQ!sZ%g022>S4uf0!us$2O2S4vO2i251b!vQ$5!#3x+g023YS4w!#9o4O4S4xO3Q1@Q!ts-cO3g025>p,2rcQ4sf1!~;%!s0&4uf!w8%3S4y!#9B,5Q!%wy%p!#@8&!v`0_O6!x4%!v[/!vM1!tS/fO3S4zQ4v!u<&!uF-Q!u&+zQ!tP1g026VS4{!t2JhO3!t/:w!u54bO4O3S4|!vJ2gO3!tR2Q!#9V5!t]Ii!t]:S4}!}64!#8M&!#86Ic!#86Jc!#8624g!}n<!}F9c!}3%S4~O1S50!}L,c!#8E/O3S51O3S52!~O,!#7e<!#46%}!#46EkQ!sy=:!syY!#51&4mQ51!#4P-!#635!s}Wn!w2,!#5X0!t0'f!w2:b!w2&53O1S54!w2,!s?&fD!#5X'b!#5<%!x~%bO1fu!#5X'bO1fyO6Q4|ef0O4i263LBA!tI$6i273HLV!s3$7f1f0O2n21010!s#$12!s/&!~Z/b!|K4^O6Q4ZQ3SQ1s!s+$!#B=&!#Wj'!$$=$f0O2!#B1'f!#B13f!#B1%!%~y0i281a!tn$8p!$&I$!#uf&_O1O1S55fEO6!tB<Q55!tC-!#CN'4^!&$/2271p!&/N&N!%}%<!s%SA!s%:!sA>AQ48!#\J$!s$/S56!s;5!s$SS57Q!&2-'O2S58g028?!#PT%!&&J$Q1O!#HJ%kO2S59!s0$p+01Gg029gS5:!vF+}Q58!vL$!&3%;!s%\!v;=56O1S5;!ucE!s$B2S5<O2S5=g02;:S5>Q!|v%?!#_g%54O2S5@Q5>Q3WO1S5A!#af&XO2S5Bg02;_S5CQ1iQ49O2S5D!#ds%1iO2S5E!sU&49!#`P%IQ4:O!&=b%S5!&;C&5G!#a#&!s\$Hg02<GS5Ig02<cS5J!t,%f1O3pB0000i292H!{w%9S5KQ5HQ5I!t9'!t-+pB1!sF$Lg02=GS5Mp+020Q1MO2S5!#bc$I!s9$!}:&I!sA&O!s4'Kp+022!s<$O!&?f/S5Pf2g02>8S5Qg02>RS5Rg02?8S5S!u>'O2Q5EeO1S5TQ5Fp-0!#:\&hg02?YS5UO1Q1?Q5UO1g02@ES5VQ10g02@cS5WQ10f2O2S5Xf1g02AAS5YQ10O1O4S5Zg02A_S5[!s8$g02B=S5\g02BaS5]!s;'CLS5^g02CkS5_Q5_g02DKS5`g02DkS5aQ!sQ&Q5^Q!sG$Q!sB$EOS5b!sB:F3S5c!tt%F^S5d!uJ$!&7<%2S5eg02GAS5fQ!sA&7O2S5gO4g02GhS5hO7g02HHS5i!t/7f4O6O7Q2[Q5_O1Q!tT9Q!tO'HlS5j!t4$IO2S5kQ5fg02IOS5lQ10Q5gQ5eO3S5mO4Q5hO7O8g02J2!sz,`O2S5ng02JTf0f2Q5QQ2Ng02KFS5oO2Q1J!s6&ff!wR$Q5oO3dg02LR!tE%f1O3O4S5pi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!{$$=i2>4__x!#AA$>i2?4__p!sB%?!yM,1}Q1N!#:<$!tZ$!zb&Of1!y=%q!{]0=!s+$>!s+$?f0Q4;!#qV'fBO4i2@7__arith!t`$@i2A7__sat19!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$C!sN'D5cstr0!s5$Di2E4cstr!s4$Ei2F1H!s1$FQ!#61+5=Q5?Q5@Q5AQ5BQ5DQ5GQ5KQ5LQ5NQ5PQ!|?$!um'0Q2hQ!|:/Q!|5$Q5Xf1Q!|5%3O2S5rO4S5sQ!{y&Q5\!yR9!yi>!zr'A!{5+tQ5fQ!yd&eQ!z'&QO2S5uO3!yl&!zlHQ5m!sq-!z]+uO3S5vQ5t!st+O8Q5nQ5!yM%:!yS%!yJ%!yB%!y:'G4__x!#Aq$G!vH,1Nf2!y%$!tt&w!y>%5qQ1OQ5wf3!#4w/!y<1Gf0p+023!y>+!#>j$4!y6%!x[%!xx%!xm/!xd%!x\%!xWu!x=-!~iAM1S5x!vz-v!~Y$!s'&fQ!sB0g!w6$!w;/!w9G!w15Q1WQ1OQ1Of!y'%f1!s&%!s>%!#38$f!#a<%!w26,!#9U$3!#{z$3!w,~!w,,!w#4!|M$1O2!|Eakg02MTS5yQ5g!vq&S5z!|#,z!{<C!vo$HQ1If0!#>f&f1!zh1!z\'+01gO2!vLSO:Q!&G_&Q1yQ59O1Q1{Q1|Q!#Cb%O2!#kJ&a!#e;+h!t<$p+01fp!#UG7b!#f+-i!#f+&p,7SMALLOCp,4FRELf6f5p!#qu/!$9v%!#qa'p+01O!xA2>Q!#Pn${!#Bj&0O2S5|!xT7Mp+021!#@M%}!#@h+!xH$!#@]03!#@]7~!}A310Q2RQ5Ug02N;S60g02NgS6!&Z<$2OPS62!sJ$yQ2}O1S63O2S64Q!sG$Q!sB&}O2S65!s4'zO2S66O3O3S67g02P9S68O2!zR'O3!#8-7!s1%!ze$4O2S69f3Q!#A>'O4!zvax!s+-g!#8,&ZO2S6:O3S6;!#8_&BO2S6<!#3Q%t!#8F3!tIWe!#8]+6<!#8W$6=!t$hkQ5yQ5e!#:<P!uz$6;!#6/+!#6%$t!th&>!#:<'O8!#:@H!#6,$i2H4__x4!s4$HQ!yt/!#6>%Wf!w9%f3!#@e'!#:a$4Q!&\d$!~l&3!#S-+Wf3!sY%4O!sP$5!#;3$6?!{;1!#;,:!s+$H!#7#%!#;-%24!#N}+p!#}I&!~R$hO7!#3rR!}}2{Q!}j9}Q!}+2!#7C3Z!{Dag!x7$!xwRv!s[0!xZI!x@+f!#9B$1NQ5wf!#?P7f0Q!v{$20O1!#?K'Z!#;DTf4f3p+01Jf2!#b7$!$iH$p!$P7&Mp!$`O&KOU!#~yOg!#~y%o!xx%e!#~y5k!#~y-g02PeS6@!yg$!#8l+!#z}'p+01mp!#|m$!$#%'6AO3S6B!#zf%T!#9N3d!#9A%n!#;Y$8Q!$$1'!&QY$!&_W$!$$8-Q6A!$#|-!sS/jO!&Qx$Q!$$6:i!$$6:g02RBS6CQ2S!#|,%n!#ym6d!#|,26!$j3'O7S6D!$$G%j!#<P&ef0!t\$g02R_S6Ef0O1Q1}!#{]$!s3&!to$!$$N%p+01f!#m\$\O3O1!s?+!#~5$!s<&S6F!u8-1!t-%T=S6!y1$dQ6BO2!$#B2j!#>&+ip+01hf0O5Q2dQ6Dp!#>>&ef0!#}x<!{g$!#}v,!z%Ph!z%%!{r$+01f!z%6!%pf0!y|An!t|$!y|/HO3S6I!y|<e!y|&o!y|4!$//3Q6H!$-sI!%qf<!y^/o!y^7!%n#36!%I+,S6J!y^&k!y^'f!y^&Q!yYIg!yY/!yC4Q!y>%eQ6I!y>5k!y>,jp!|@$!y>'Jp!yR'f!y>M!y<Pi!y<&!$-_%g!y<6m!$4:Jo!tw$!y9/K!xEJk!$4:Jl!wd'h!$3=%lp!|g&3S6L!$4:1l!$4:1l!$4:,6M!$4:=n!$4:N6Mp!$4:[!sb9!$4:,6L!$4:-6KO3S6N!$4::l!y^,kp!|;$!$4:>i!$4:@20!|S7f!|S4!$XA+7p!{#'g!$4:0!s'$hQ6L!$PHR!{$Hj!{$&2!uM%h!{$6n!#5>L2!#z3$!{'/OO3S6P!#5>;g!#5>$21!#5>FO!{wJl!#5>F21!wi7g!wi4P!#5>-!|''m!|X+!#5>Pi!#5>FgQ6P!#5>4m!z^,!}m$k!#5>'Qp!zr'h!#5>F!y,Gk!y,&3!{T&!y,12p+01o!y,N!yr%!y,/RO3S6S!y,<h!y,&2!#BC62Q2F!#BC5R!#BC72Q!&m='!yF31^f4!#G;$!yL$m!yLH2!yL7h!yL4S!yL/T!yL&n!yL'i!yLQj!yLGhQ6S!yL5n!yL,mp!#@C$!yL&Tp!y`'i!yLE!#;\Om!yS&5!yS%k!y=$S6U!#3]/21!#;_I!#\F$j!yS/!$Hs%S6W!~iDof1O2S6X!#;eE20!we'l!#:h$!#4|$l!#;8$Y!#;e0!#M;$!#;e+20!#;e-Z!#;e<22!#;eOZ!#;e]Z!#;eBY!#;e/VO3S6[!#;e9!uV$!y_&o!yo$f0O5S6\Q!#;h:m!#;hA4!|W7j!|W4[!|W/]p!#Gr&kf0O4S6^!#;n+!s=$lQ6Y!#;nR!{14!zh-4!zh5!#5@46[!#4v;j!#4v%4!#4v64!#4v$!{+'!s>/!#4a=6f1O2Q!{8:!#4X$6]!{83k!#3wPl!#3wFjQ6[O2!s6$\Q6^!w9;Q!#3/<n!#3/%6!yH%l!#9\05!|<$f1!wB11!#9\<4!u`$!#3/-_O3S6`!wd<k!wd&5!#iJ$!wd15!#9\8_!#9\75!wy@7!#9\+20!#9\G5!|'7k!|'4!&y:,S6a!xc&1!#4u'f1!xc+1!xc/1!xc8m!#Tu73!#Tu,!xv9kQ6`!#9o321!#36'!#6E$of1!#9o%ap!#3J&lf!$ou;!#9gN21!y^&9!y^%o!#FC425!#9dJ7!zW$!y[/b!#9d&c!#9dB2!'+y$6d!#9dF4!wm&20!#8g%4!y5%0O3S6e!#9d14!#9d14!#9d-f!#9d=6!#9dOf!#9d]f!#9dBe!#9d/bO3S6g!#9d:4!yT,!vB$2!#NK>21!#9aA8!|\7n!|\4g!|\/h!tE$!zx%!#NN-!s:$20Q6e!$[bR!zz90!zz&8!zz%!&4J17!v'$f3!#5Z04!#9v1g!#58;n!#58%8Q1If4!#5818!#9v%c!#4{18!#4{?:!#9v$d!#9v>h!{J21of4!#49'4!#49-4!#496!{l$!#4946!#49CnQ6g!#494!yc54!#49%!xS/4!#49;!w;%5!#9o<8!#5$$!#3:,iO3S6j!w]<o!w]&9Q1If5!w]29!#9o8i!#9o79!wr@;!#9o,4!#9oG9!|97o!|94j!|9/k!x\&5!#5$'f5!x\+5!x\/5!x\81!x\87!x\DoQ6j!x\55!x\,4!xa$f5!x\&k!xp+0f5!x\9!#9mO5!}q&=!#44$3!#9m59!#9mJ;p!#J9$!yY,l!#9m&m!#9mC7!#9m$n!#9mF8!wk'4!#8p%8!s3$!#9@$o!#9m18!#9m18!#9m-p!#9m=:!#9mOp!#9m]p!#9mBo!#9m/lO3S6q!#9m:8!yR,7p+026!#9m?5!#9mA<!|Z622!|Z4q!|Z/r!tE$p!zv$!#9m/!s:$4Q6o!#9mQ6@f7!#4h<:p!#C1$!z5'O3!#4b:22!#4b%<Q1If8!#4b1<!#9A%m!#4M1<!#4M?>!#9A$n!#9A>r!zv33f8!#3c'8!#3c-8!#3c74!#3c7:!#3cB22Q6q!#3c4!y758!#3c%!x#/8!#3c9!vw93!vw&=Q1If9!vw2=!#8[6!wM$!sa$!#37-s!#8o7=!wH@?!#8o,8!#8oG=!{;73!{;3!}#,sO3S6t!{I/u!x@&9!#48'f9!x@+9!x@/9!x@85!x@8;!x@D3Q6t!x@59!x@,8p+027f9!x@&up!xT'4f9!x@7!#8{O9!#8{%A!#3B$7!#8{5=!#8{J?p!#IP$!xj,v!#8{&w!#8{C;!#8{$x!#8{F<!wi'8!#7~%!z4$8!#8N$y!#8{1<!#8{1<!#8{-z!#8{=>!#8{Oz!#8{]z!#8{By!#8{/vO3S6{!#8{:<!yP,;p+02:!#8{?9!#8{A@!|f76!#8{3{!|X/|p!#7i&7!#8{0!s:$8Q6y!#^JR!#4L45!#4L%?Q1If;!#4L1@!#8E%w!#3{1@!#3{?B!#8E$x!#8E>|!z@37f<!#3''<!#3'-<!#3'78!#3'7>!#3'C6Q6{!#3'4!xY5<!#3'%!wI/<!#3'7!v6/A!#7t:@!sh$!~0/}!#7t7A!vw@C!#7t,<!#7tGA!z477!#7t<}O3S6!%V-,S70!wo&=!#31'f=!wo+=!wo/=!wo89!wo8?!woD7Q6~!wo5=!wo,<!wt$f=!wo%70!x'+8f=!wo5!#7rO=!#7r%E!~9%;!#7r5!&BkJ2Cp!#GU$!xh+71O!#{+G2?f1O2S7!$+$F2@!wd'<!#6r%!z/$<f0O3S73!#7o1!&Bz12!&Bz-74!#7o=!&BzO74!#7o\!sb9!#7o,73!#7o-71O3S75!#7o:@!yK,?p+02>!#7o?=!#7oAD!|a7:!|a375!|S/6!tE$p!zo$!#7o/!s:$<Q73!#7oR!~q+!#3x:Bp!#A3$!#Ip,!#3u4D!#3u?Ff1O2Q7!#3l>76!z?3;f@!~}+@!~}/@!~}8<!~}8B!~}D:Q75!~}5!xX5@!~}&!wH/@!~}6!v4/E!v4@G!#7',@!#7'GE!yH7;!#7':p!yz$+02;!x'/S77!yg/8!w=&A!~V+fA!w=+A!w=/A!w=8=!w=8C!w=D;Q77!w=5A!w=,@!wB$fA!w=&8!wQ+<fA!w=3!#7:O!&Ff%2I!}\%?!#7:5!&FiJ2!tx$>!#7:-9!#7:IC!#7:$:!#7:F!&Fo&2!&Fo%!xD%!&Fo$7;!#7:1!&Fo12!&Fo-7<!#7:=!&FoO7!'4X]7!'4XB7!'4X/79O3S7=!#7::!&Fo+!#;h$!&Fo?2!&FoA2H!|p7>!#7:3!'4j,S7!~k$Bp!zm$!#7:/!s:$@Q7;!#7:ZG!#3F?J!#6T$:!#6T>>!yY3?fD!~=+D!~=/D!~=8@!~=8F!~=D>Q7=!~=5!wr5D!~=&!vb/D!~=4!ur5K!#6:,D!#6:GI!xH7?!#6:>H!sH$!#6:0?!xg/@!v{&E!}V+fE!v{+E!v{/E!v{8A!v{8G!v{D?Q7?!v{5E!v{,!~~$CfE!v{&@!w7+@fE!v{1!#68O!&I>%2!&I>$2!&I>52!&I>J2Kp!#D5$!#68+A!#68I!&I>J2!&I>&2!&I>%!x?%!&I>$7B!#651!&I>12!&I>-7C!#65=!&I>O7C!#65]C!#65BB!#65/AO3S7D!#65:!&I>+!#:c$!&I>?2!&I>A2!&I>62!&I>37D!|L/E!tE$p!zh$!#65/!s:$DQ7B!#{~R!#3%0M!#3%,F!#3%A7E!yJ3CfH!~%+H!~%/H!~%8D!~%8J!~%DBQ7D!~%5!wc5H!~%&!vS/H!~%2!#5J4M!w]7C!#5J>L!sH$!#5J0F!w|/G!vG&I!|k+fI!vG+I!vG/I!vG8E!vG8K!vGDCQ7F!vG5I!vG,!~;$GfI!vG&!v[,DfI!vG/!#5HO!&KD%2!&KD$2!&KD52!&KDJ2Op!#BC$!#5H+!$_4I2!&KDJ2!&KD&2!&KD%!x=%!&KD$7I!#5H1!&KD12!&KD-7J!#5H=!&KDO7J!#5H]J!#5HBI!#5H/HO3S7K!#5H:!&KD+!#9s$!&KD?2!&KDA2!&KD62!&KD37K!|J/!wT$Jp!zf$!#5H/!s:$HQ7I!#5HR!~M1O!tb7E!~M?N!sH$!#U23!t~$!y=&K!yj'FfK!~G+L!~G/L!~G8H!~G8N!~GDFQ7K!~G5!x'5L!~G&!vs/!$]P/!ty&M!ty/M!ty8I!ty8O!tyDG!vj0P!s9$!#690M!u@5M!u@,!u1$KfM!u@%!x2%Q!x27G!yn4!'%l,!v2+HfM!uv,!#5=O!&N9%2!&N9$2!&N952!&N9J2Sp!#AK$!#5=+N!#5=I!&N9J2!&N9&2!&N9%!wA%!&N9$7!&~~12!&N912!&N9-7!&~~=2!&N9O7!&~~]7!&~~B7!&~~/7NO3S7!&~~:2!&N9+!#9h$!&N9?2!&N9A2!&N962!&N937!'#2,S7Rp!#3`&!&N<0!s:%LQ7!'#AR6EfO!}|/P!}|8L!}|8R!}|DJQ7Q!}]5!ve5P!#3w%!uU/P!}#-!tm+Q!tm8M!tm8S!tmDK!#3k/T!s9$!#3k0!$_s42Q!u4,!|&$OfQ!#3k-U!xD7K!xD4S!#3k0!u~$LfQ!uj'!#3iO!&PJ%2!&PJ$2!&PJ52!&PJJ!#?l'!#3i+T!#3iI!&PJJ2!&PJ&2!&PJ%!w?%!&PJ$7U!#3i1!&PJ12!&PJ-7V!#3i=!&PJO7V!#3i]V!#3iBU!#3i/TO3S7W!#3i:!&PJ+!#8<$!&PJ?2!&PJA2!&PJ62!&PJ37W!#3i-X!tE$p!{@$!#3i/!s:$PQ7U!#3iP!}p&S!}p8P!}p8V!}pDNQ7W!}Q5!v[5T!#3_%!uK/T!|s+!t^5Q!t^8W!t^DO!#3P/!t<$O!#3P0Y!t}5U!t},!{i$SfU!#3P-Y!x'7O!x'4!&/00!uo%Pf!wk&!#3NO!&Ra%2!&Ra$2!&Ra52!&RaJ2[p!#=}$!#3N+Z!#3NI!&RaJ2!&Ra&2!&Ra%!w=%!&Ra$7[!#3N1!&Ra12!&Ra-7\!#3N=!&RaO7\!#3N]\!#3NB[!#3N/ZO3S7]!#3N:!&Ra+!#5e%!#3N?!&RaA2!&Ra62!&Ra37]!#3N-!x;$!wB$!&Rd0!#7~%Q7[!#l%R!}a1S!}a8Y!}aDRQ7]!}B5!vN5X!#3A%!u>/!+_[%!ss,S!~V0\!s9$!~V1_!t:5Y!t:,!zq$WfY!~V/]!w37S!w34_!~V1!#;d$fYO4!~TRY!~T&a!xy%W!~T6]!~TK_p!#<h$!~T,`!~TJ[!~TK\!~T'X!}W&!w;$X!~#%a!~T2\!~T2\!~T/b!~T>^!~TPb!~T^b!~TCa!~T0`O3S7c!~T;\!yp,[p+02Z!~T@Y!~TB`!zG7V!zG4c!~T/d!tE$p!{<$!~T0!s:$XQ7a!#KgR!uD$U!|v0!yH$U!#YQ/2!v%E\!~/&!tq/\!|=$!sa2!&Pv+!ys%[f]!}V/!&PG62W!#[Q>`!sH$!#[Q8!to+Xf]O4!}pP]!}p&e!x=%[!}p6a!}pK!so$Z!}p/e!}pJ_!}pK`!}p'\!|s&!v5$\!}C%f!}p2`!}p2`!}p/g!}p>b!}pPg!}p^g!}pCf!}p0eO3S7h!}p;`!z2,_p+02^!}p@]!}pBd!za7Z!}p4h!}p/ip!|h'[!}p1!s:$\Q7f!#InR!uU-_!uU,!su$]f_!}D&!tE/`O4f5!~P&[!|P0!}j$[!~P4!v6$0Q2@!sS0!#@A&!#<u-jO1!&3/$!#97$!sb-AQ!sC%A!sC7:!sC&:!sC6!'Lm&!sI$O!'X<,!sQ&2!sS6>!sS+@!sx=?!sK+A!sK;g02UOS7k!tJ-!tr+!&;B$!sX'!'&:&!sP$S7lO1!&3b'!t$$!t&1!#4u07l!y5%S7mQ3U!s5$S7nO!'Xk6!st+!sU$!'5j+!s<+!t4%NQ1IQ!si%NQ7oQ7m!yc7!#5\Ob!#5\%j!|%%`!#5\5f!#5\Jhp!zj%!#5\+p!#5\Id!#5\Je!#5\&a!#4_%!#9J$!#5/$q!#5\1e!#5\1e!#5\-r!#5\=g!#5\Or!#5\]r!#5\Bq!#5\/pO3S7s!#5\:e!#3,+!~P$c!#5\?b!#5\Ai!#5\6_!#5\3sO1S7t!zy'u!#=%$!yi$`!#5_0!#GM$Q7q!#L#R!#4S6gp!#E=$!#>R-!~t&^!#4P4s!#4P'_!#4P4s!#4P'_!#4P:s!#4P3_!#4P<s!#4P,_!#4P:s!#4P,!sK87k!tE-!tm+!#4K67t!#4C-_!#4C57uQ3U!sN$S7v!#4-:!#M#'S7!'7w+!s<+!#4--v!#4-%wQ7u!x27!wB0!w{/i!y+$!#9P0x!wa+`!wa5x!wa+`!wa;x!wa4`!wa=x!wa-`!wa;x!wa-`!wa;x!wa1`!#9-<xO1S7y!wi/`!#9-By!wO'z!w~$yO1S7{!w~;!%:^'S7|!w~,`!w~6{!w~&|Q7z!w|6!#9+Nf!#9+%n!#3Q$d!#9+5j!#9+Jlp!~{$!#9+,}!#9+Ih!#9+Ji!#9+&e!#8/%!zH$e!#8W$~!t6&Q!sS,!#9+/i!#9+,8!%D1%!#9+7k!#9+N80!#9+\!sb9!#9+-~!#9+/}O3S81!#9+:i!#9++hp+02g!#9+?f!#9+Am!#9+6c!#9+281O1S82!zw&83!#9+$gp+02d!#9+0!s:$eQ7~!#9+X!#4/0kp!#LQ$!#9+0!~H$b!#4+381!#4+'c!#4+981!#4+3c!#4+;!sS'@!sx=?!sK+A!sK<7k!tE-!tm+!#4+682!#3|-c!#3|583Q3U!sN$S84!#3g:!#WG'S85!#3g+c!#3g4!si%NQ85Q83!wk5!v{0!w\/m!xe$!#8e/86!wB+d!wB;6!wB4d!wB=6!wB-d!wB;6!wB-d!wB;6!wB1d!#8H;86O1S87!wJ/d!#8HA87!w0'8!w_$7O1S89!w_;d!w_,:!w_,d!w_69!w_&:Q88!w]4!#8FN!%ia%3!%ia$2!%ia52n!#8FI30p!#H8$!#8F'8;!#8FIl!#8FJ!%h1&2i!#7I%!z%$i!#7q$!$[x%!#8F'm!#8F1m!#8F-!$r-%!#8F7o!#8FO=!#8F]=!#8FA8<!#8F-8;O3S8>!#8F:!%j'+!#<q$k!#8F?j!#8F@3!%lx62!%lx38>O1S8?!zu'@!#8F$kp+02h!#8F0!s:$iQ8<!#8FX!#3h0op+02f!#8F2!}v$f!#3e:>!#3e3g!#3e<>!#3e,g!#3e:>!#3e,g!#3e:>!#3e0g!#8%9?!#3]-g!#8%6@Q3U!sN$S8A!#3H:!%Nl'S8B!#3H+g!#3H5A!#3H%BQ8@!wL3!v\6!wC-3!#30$!#8,0C!v{4h!v{=C!v{-h!v{;C!v{-h!v{;C!v{1h!#7b<CO1S8D!w'/h!#7bBD!vi'E!w@$DO1S8F!w@;!#ar'S8G!w@,h!w@6F!w@&GQ8E!w>2!#7`N!%a^%3!%a^$2l!#7`432!#7`J4p!#Fl$!#7`+!$OVI30!#7`I31!#7`&!#74%!y\%!#73%!$OV131!#7`031!#7`-!$OV=33!#7`O!$OV]8!$OVB8!$OV/8HO3S8!$OV:!uV$!#7`$!#<3$o!#7`?n!#7`A!%dV62!%dV38KO1S8L!zs'M!#7`$o!yb$!#7`0!s:$mQ8I!#7`W!#3I7!xx$j!#7f0!#3F1j!#3F<K!#3F,k!#3F:K!#3F,k!#3F:K!#3F0k!#7C9L!#3>-k!#7C6MQ3U!sN$S8N!#3%:k!#3%+O!#3%+k!#3%5N!#3%%OQ8M!w,1!v,6!vv/5!x,$!#7A0P!vL-l!vL;P!vL-l!vL;P!vL1l!#6l<PO1S8Q!vT/l!#6lBQ!v:'R!vi$QO1S8S!vi;l!vi,T!vi,l!vi6S!vi&TQ8R!vg0!#6jM32!#6j%:!}7$30!#6j56!#6jJ8p!#E8$!#6j+U!#6jI4!#6jJ!%\b&31!#5m%5!s3$!#6=$V!#6j15!#6j15!#6j-W!#6j=7!#6jOW!#6j]W!#6jBV!#6j/UO3S8X!#6j:!%^I+34p+033!#6j>32!#6jA!%aQ62!%aQ38XO1S8Y!zq'ZO7p!#5[%30!#6j/!s:%1Q8V!#6j^!~r17p+02n!#6j4!~o$n!~o;X!~o-o!~o;X!~o1o!#6=9Y!~g/o!#6=6Z!~R$YO1S8[!~R;o!~R,\!~R,o!~R6[!~R&\Q8Z!vV/!u^6!vG/9!wV$!#6;0]!u},30!u};]!u}030!#5n<]O1S8^!v,-!s{$!#5n?^!uk'_!vB$^O1S8`!vB:!st&!sU$a!vB+!s<+!vB/!+H}%8aQ8!+H},!#5lO6!#5l%>!|9%4!#5l5:!#5lJ<!{c%!#5l,b!#5lI8!#5lJ!%YQ&35!#4o%!x^$5!#5?$c!#5l19!#5l19!#5l-d!#5l=;!#5lOd!#5l]d!#5lBc!#5l/bO3S8e!#5l:!%[8+38p+037!#5l?6!#5lA!%^N63!%^N38eO1S8f!zo'g!#5l$!s'$4!#5l0!s:$5Q8c!#5l^!~K1;p+032!#5l4!~H$2!~H;e!~H13!#5G9f!~@/3!#5G6g!~'$fO1S8h!~';!$:t'S8!+EW+!s<+!~'/!+GJ%8iQ8!+GJ=7k!ux0=!w/$!#5E0!$/d034!#4x<jO1S8k!u^/4!#4xBk!uD'l!us$kO1S8m!us;4!us,n!us,4!us6m!us&nQ8lO!#4vV:!#4v%B!{C%8!#4v5>!#4vJ@p!#AP$!#4v+o!#4vI<!#4vJ!%VS&39!#3y%!x7$9!#4I$p!#4v1=!#4v1=!#4v-q!#4v=?!#4vO!,t|]8!,t|B8!,t|/8oO3S8r!#4v:!%X:+!#9I$;!#4v?:!#4vA!%[P63!%[P38rO1S8s!zm't!#4v$;p+038!#4v0!s:$9Q8p!#4v]!}|2?p+036!#SP6!}y%6!#4Q9s!}q/7!#4Q6t!}\$sO1S8u!}\;!%Mv'S8v!}\,7!}\6u!}\&vQ8tO!#4O0!#3['!uN/A!v]$!uN1S8w!u+/8!#3wBw!tj'x!uA$wO1S8y!uA;8!uA,z!uA,8!uA6y!uA&zQ8xO!#3uT>!#3u%F!zB%<!#3u5B!#3uJDp!#?Y$!#3u+!+?AI3@!#3uJ!%S4&3=!~x&!w`$=!#3H$!+?A13A!#3u1A!#3u-!+?A=3C!#3uO!+?A]8!+?AB8!+?A/8{O3S8!+?A:3!%Ts+!#8H$?!#3u?>!#3uA!%XB63!%XB38~O1S9!'`r$1S9!$RR$!~f%<!#3u0!s:$=Q8!+?GU!}J8Cp+03:!#3r1!}G-:!}G691Q3UQ90O1S92!}2;;!}2+93!}2,;!}25!si%NQ93Q91!#3K/!~]5!u32E!v?$!#3W194!tF'5!tu$4O1S96!tu;<!tu,7!tu,<!tu66!tu&7Q95!#3#SB!#3#%J!yL%@!#3#5F!#3#JH!xv%!#3#+98!#3#ID!#3#J!%Oy&3A!~&&!w0$A!~R$99!#3#1E!#3#1E!#3#,9:!#3#=G!#3#N9:!#3#\!sb9!#3#,99!#3#-98O3S9;!#3#:!%Q`+!#7R$C!#3#?B!#3#A!%U/63!%U/39;O1S9<!zi'=!#3#$!}s$@!#3#0!s:$AQ99!#?vX!|~@!uj$>!|~3>!td%!|{$!#{`$!|x8>!|x'!|u,>!|u53UQ!u]%!s6$!sk4!%Wg'Q9=!#30'!s_'!t|2I!v<$!t|3?!t'=@!t'+!sB/!sX%!s\$!~POF!~P&N!xu%D!~P6J!~PKL!xG%!~P-@!~PJH!~PK!%M#&3E!}S&!v\$E!}{%A!~P2I!~P2I!~P/B!~P>K!~PPB!~P^B!~PCA!~P0@O3S9C!~P;!%Nf+!#6{$G!~P@F!~PB!%R563!%R539!+tZ+9D!~M%!#3y$!~M1!s:$EQ9A!~MS!|C:Kp+03B!#>N2!|@;!tr+Q9DO2!'I23!sT2!,\?%S9EO!'jz$IQ1{Q9!+n4$!'>\%>!#4';P!ue%!th4S9F!su0F!su%!'J923TQ!-xF$N!'J6$3T!'J633V!'J65!'J351!'J</Q60!'Ii0yQ63O1S9GO2S9HQ67O3Q!'I\@!s+/!'IN$f4!'Im/6O2S9If7!'Im+S9JO4f2!s7,f1!sn87!sn07O2S9K!sn1LO4f3!sb1!sR$5O2S9M!sR/!s^1N!'KBdkQ5f!'S5,9O!'Ilcf!']V,d!y4%P!'Jpg!'M7&9PO3g02W4S9Q!s<'!t@+A!-yh$9R!zA%!'g?'!tX&SO3S9T!t]g9TQ!tM,eQ5tO3S9U!'MQm!u1%8O2S9V!s}4!'jR7Q9O!'HZF!tt+!'M_&!'McP!s+$Hi2I4__x5!s4$Ii2J4__x6!s4$Ji2K4__x7!s4$KQ!}n8!~R$f0O2S9W!s3&7O2!#A9'f2f8O2Q1Wf6!|@%XO3!sC,7f!v5$YQ1Wf4f5!#@M$H!sj+!#?v%!|M%ZQ1Nf5Q9X!#3\2!s+8!'Nc7!s+$I!s+$J!s+$Kf0!#7^5V!#9P%!#>a+[O3S9\O1S9]!#BR-MO1!#@o1!s>-O!$Ij$3WQ3Y!+^729]!#:,&^f5f:f>p!&nq%3KO<!'L&@i2L5cstr1!s5$L!'L94!#CM+!#ET=Mp+03D!#8O4O1S9_!#N[%_Q3ZO!'}]$W[p!#:n&Ip+03Op!#;u&Fp!'M/%3E!t/0N!s9$!t//S9`p!#S{&>p!#H+'p+01Dfkfgfcf_foOB!#AT/K!#AT1!#A'%!tC$O3S9a!#AW=M!sR,N!#AZ=6EQ9aO1!#@~,a!#@~A!tY'!uz&1LO3!s,$Q9`O<!#>d$!u;0!%e513L!tg,MO3S9!%28=3N!sR,O!u;Bb!u;0b!u;H!x$$H!tX&!s,$!x40!xV$F!y=0!uW$!#I4OL!#I4%T!{v%J!#I45P!#I4JRp!#Dq$!}Q,!,C:I3N!#I4JO!#I4&K!vB&!u{$K!#H_$!,C:13O!xI2O!#I4-!,C:=3Q!#I4O!,C:]9!,C:B9!,C:/9cO3S9!,C::!uV$!#I4%!~@$M!#I4?L!#I4AS!#I46!#4f39!,C:0!#4j$J!#I10!s:$KQ9!,C:R!x7+N!x72!}-/O3!x7Ep+01R!}WA!y80p+01PO3S9g!}l0g!}lH!zP%!si&!s,$Q9f!}P&!tv;R!tF,S!tvGP!sV,QO3S9h!tv0h!tvHPp!#3i%1Q!tv%Q!#3d/S!x7$!#3d2!#3bOP!#3b%X!z/%N!#3b5T!#3bFQ9!,\JI3R!#3NJS!#3N&O!v+&!ue$O!~y%i!#3N1S!z=2S!#3N-j!z=>U!#3NOj!#3N]j!#3NBif0Q9\!#3@:S!#3@+Rp+03Q!#3@?P!#3@AW!#3@6MQ9^!#3%$Qp+03N!#3%0!s:$OQ9iO!%O-T!w=4T!|+,U!|\GS!sV,TO3S9k!|\0k!|\H!yV%!si&!s,$!w5$!~R%!t8+!th/O3S9l!t80l!t8HTp!}s&1U!t8%!%FN/3!#5w&!}n/!}lPT!}l&\!x[%R!}l6X!#>PJZ!xJ%!#>P,m!~$JV!~$KW!~$'!v>'!wU%!}S%n!~$2W!~$2W!~$/o!~$>Y!~$Po!~$^o!~$Cn!#>P/mO3S9p!~6;W!~6,!uv$U!~6@T!~6B[!~67Q!#>P3p!#>P0Up+03R!~M1!s:$SQ9n!%O#R!|W'V!|W,WO3!|T/!xG0p+01XO3!|fH!}}+!sX$+01XQ9pO<g02YAS9q!|OMW!|O&_!vt%U!|O6[!|OK]!w^$!|O/r!|OJY!|OKZO1O3S9s!vu$!v&&!}n$!/6P$9!,LR13Z!|R2!/6V-9!,LR=3!/6YO9!,LR]9!,LRB9!,LR/9rO3S9!,LR:3Z!|R,Yp!#5S$!|R>W!|RB^!|R7!/6k39!,LR03Xp!}s&!|R-!s:$VQ9!,LRMp+01]Q9q!{%DV!{%&^!~w&!{%0p+0!yy%Z!{+6!s@$1^!&bC93\p!#<^$!{6,wO!$DR1!sj-!&Rs<p+01`f1O!&D#%3X!{TKY!#8}&U!#8$'!vy&3S9x!{Q2Y!{Q2Y!{Q/y!{Q>[!{QPy!{Q^y!{QCx!{Q0wO3S9z!{Q;!%gs+!yt%W!{Q@V!{QB!%hJ63!%hJ39!-%v+9{O7S9|p!#73&T!{W1!s:$UQ9x!{WEp!,/k${!{F;!%tL%3!%tL$3S!{F4]!v,%!,5S$!{I8]!{I;[p!#O7$!{I,!%=X'S9~!sm6!/V3':0!{O9_!{O-!%u$5S:1!{R9X!tB$:2!vj$!zX&!xF$T!uO$O3S:3O3S:4!{[0!%u413X!#<9+!sY$5O3S:6!{a<Z!sU,[!{d:S:7!{g0:5!{g]!sb9!{g-:3!x4&!{j+}O3S:8!{j%!/TyB!ul%8!|73!%r@+!zT%V!sN%!|:3!u{'!#>F$!|=B!%un63!%un3:8!#8h0!#QW$!tM%!|:-!s=$TQ:!&s,1S:9O2S::O2S:;O2S:<O2S:=O2S:>O!|D$UQ4{Q9~Q:>p+01IQ4{Q:0Q:=p+01E!s4$1Q:<p+01A!s4$4Q:;g02Y[!yT,Q!z0':3g02Zop!z53!%\b$\WS:?!#6g+f0O2g02]e!vb$NQ1V!{\%H!+lZ%V!+=y%O2Q!s]+ZO1f1O2f0O3Q:?Q9sf1O2ei2M2Hx!~g$M!s+$1O6!tz$6Q::f9!s1$7Q:9f5g02^?S:@!#3&$me!-Yj+Q4fO4S:Ag02_S!z%%!{>&!zhMp,2H!-iB$g02a6S:B!/jz'S:CQ1}Q:Bp,1Sg02bNS:DO2S:E!s=%!,I{1:F!s='!,IZ/:G!s='!,%,,2S:H!s=&!,HY0:I!s=&!uZ/2S:J!sQ$!,GD0:!tr$LO2S:MO2S:NO2S:OO2S:PO2S:!&<6$Q:CQ:QQ!v]$!#;>0p+01\O3!vl1f0!sW&1}Q:EQ:P!s`0_!s`,`!s`7!sW$1}Q:FQ:O!s`0c!s`,d!s`7!sW$1}Q:GQ:N!s`0g!s`,h!s`7!sW$1}Q:HQ:M!s`0k!s`,l!s`7!sW$1}Q:IQ:L!s`0o!s`+20!s`7!sW$1}Q:JQ:K!s`/43!s`,4!s`7JQ:Kp+03h!#5'F4!'hk$g02cXS:Rp+042O1!tG$!{t$+0!,XT$Q:D!#;A$!s=,!,250!sB3|!sB>!,0k-!sB2!,/B/!sB2!u`0Q1}!#zz+!,/X+1O2S:SQ1N!#zt$!s5$TQ4!zq$U!#zT%2O2S:Vg02e6S:W!t,&7f4f3O4!#7<$S:X!#7E'000i2N4len'pB112Ni2O2P!s2%O!vY%fIS:Y!tu+!0#''SO2S:ZQ!0%Z&!s5$[!u0$g02g`S:\!w5-!#}>+o!uB0]Q1NQ:TQ1uO2S:^Q!th1!t`%!tZ+Q1l!wa53!s?/!v~/!s?1!~W/!#}v%Q1tO2S:_!sK&3!+xp-t!#:`&O!#Ba;!zt08!zt,9!zt7!z9$4!z925!z995!z9>5!z9>5!z9>5!z9>5!z9;:SQ:UQ:VQ!y]+:!y]1`!ws?!yJ+5Q:ZQ!y1&Q!y+%5!y+/:]Q:^Q!ssA!wi%5!xh;5!xh;5!xh3!x]+6!x]S!vQ/6!x$96!x$>6!x$>6!x$>6!x$>6!x$M;!x$1a!x$H6!x$56!x$6a!x$E6!x$;6!x$;6!x$<7!x$P!}]0<!}],=!}]7!vw'8!xN99!xN>9!xN>9!xN>9!xN>9!xNM>!xN1b!xNH9!xN59!xN6b!xNE9!xN;9!xN;9!xN<:!xNQ!vO/:!wg>:!wg>:!wg>:!wg>:!wgM?!wg1c!wgH:!wg5:!wg6c!wgE:!wg;:!wg;:!wg<;!wgN!}50@!}5,A!}5?<!x5>=!x5>=!x5>=!x5>=!x5MB!x51d!x5H=!x55=!x56d!x5E=!x5;=!x5;=!x5<>!x5O!vM/>!wI>>!wI>>!wI>>!wIMC!wI1e!wIH>!wI5>!wI6e!wIE>!wI;>!wI;>!wI<?!wIL!|V0D!|V,E!|V?@!wo>A!wo>A!wo>A!woMF!wo1f!woHA!wo5A!wo6f!woEA!wo;A!wo;A!wo<B!woM!vK/B!w'>B!w'>B!w'MG!w'1g!w'HB!w'5B!w'6g!w'EB!w';B!w';B!w'<C!w'J!{r0H!{r,I!{r?D!wQ>E!wQ>E!wQMJ!wQ1h!wQHE!wQ5E!wQ6h!wQEE!wQ;E!wQ;E!wQ<F!wQK!vI/F!ve>F!veMK!ve1i!veHF!ve5F!ve6i!veEF!ve;F!ve;F!ve<G!veH!{60!$Mo+2M!{6?H!w3>I!w3MN!w31j!w3HI!w35I!w36j!w3EI!w3;I!w3;I!w3<J!w3I!vG/J!vGMO!vG1k!vGHJ!vG5J!vG6k!vGEJ!vG;J!vG;J!vG<K!vGF!zR0!$Gn+2Q!zR?L!vmMR!vm1l!vmHM!vm5M!vm6l!vmEM!vm;M!vm;M!vm<N!vmFg02iCp+04Sp+04Q!#ub$4!$D064M!$^2=4V!sH$!$@E/!#u~-4Np!&u0%4GfN!v4$!#sl$y!w`+O1S:m!,>Q%f0Q1WQ:mQ!,=M$!x'/2S:nO1S:!-^y%Q:?!u&&!&uy64O!u&?X!sH$!u&9!#g+$pg02jlS:q!u$${g02kHS:rQ1WQ1Og02khS:sQ1OQ4L!0b;+S:t!-@O&!-@C$:uO2S:vQ:s!u@,!s:%wO2!s^/xO1S:yO1S:z!vA-WQ:w!,\US!,[uDS:{O2S:|!,6l$Hf3!t8$|!,c9$!$'O%4f1Q:xg02lHQ:x!,g>$g02lfS:}Q:tQ!-C4$!uB%~O2S;!{T$!$dO%!,G?$Q!u[1!t#'!,h2%:}!v1-!sh$1!sh2Q;0!y'%!sh3g02mCS;2Q!w5&9O1S;3O2S;4!$%J&0Q;3!,tu$;5O1S;!0je$0!sX$WQ29Q;3Q!u?%!s_%7O2Q1K!s6,8!$'q+S;9g02mdS;:!sF,;!#kv%!s4%<!ww'IQ;8!vr$Q;8!sB$!$jq&S;=g02nKS;>!sk,?!sO$!tv$2S;@!sk$!s7$!sk%NQ;8!sB$!sk,Ag02o2S;B!sk,CQ;5!ui'7!ui$!sS'Dg02oXS;E!sS,F!sS-8Q:!~x+S;G!sd$!s=$10Q;!#rZ,!s`%HQ!vb+!s@+!vh/!sU2I!vn%!s<2J!vt/KQ;:!sG3LQ!vj0J!vj&J!vj2MQ;>!sa3NQ!v`0J!v`&J!v`2OQ;B!sa3P!v4-I!va0QQ;E!sT3R!sT-!#=C+!sZ,S!sk$!sC$10f5Q5QQ5RQ!,af$!u=%Q;<eS;TO1S;UQ1}Q9W!#5O$!sD%S;Vf=Q!sE%W!v'+!$rM$Hf!ym%S;XO2S;Yg030>S;Z!sM&:|fBO2S;[Q1HfB!~4%Q:zO2S;\O2S;!&{8$Q!sF0g030eS;^Q1IQ:xO2S;_O2S;`!tY%ag031BS;bQ;[Q;]!sa1Q10f0!$'n$!ug$^!$ta%!s9%S;cQ:xO1S;dO1S;eO2S;fO2g031kS;gQ;[O1g032IS;h!~X$!,P&$!sy-!,Dx&;gQ1H!,^Q$O1i2P1y!sH$P!t6'ifBfBQ5QQ10fBO2Q;\Q;fg032n!s~'!s%/W!u,1!s18W!sS&!sz$g033!,y$%g0347Q1W!t[&4O2i2Q1m!s]$Qi2R1n!s1$R!w>$|!se%Q:|O2Q:zQ;eg034[S;jg035@S;k!td-{!s%$!t\8;k!so&1{f0O1!v~'Q:yQ;dQ;j!vA$!sr':r!sl0{Q;cg035_Q:xQ:x!t`'xO2O<O<OBS;lO<O6fAO4Q!x[$6L!xw,mQ1n!|a&!s:&!{^'_Q:x!&kC'NQ:x!|t$!sD,1I!0T6$S;n!s5$0Q!,mR$!#;c$4>O1S;oO1S;pO2S;qQ!,mW';pO!,mW'4Q1i!s7$S;rO!,R#0;s!,lz%!,mJ$;p!,mJ+!up$9S;t!,mD/!sh0!sF$up-0!,eL,!s%'!%/V19H!s/%g036nS;v!s1%7W!s-%88!#=W&;wQ64O3!%04&5!%0=22z!sM%xg038VS;y!sg%9?!vO$!~0$zQ66O3S;{O3S;|!,{z$!%0cF69!%0279M!,SI-S;}!%/0Ea!%-PZ6<!%&`&!,l_97O6S;~!%+#E!s=8g039h!tjVj!v|+<0Q9QQ5k!%'`&6S<1!,MAIt!%-F'g03:LS<!xB$<0!,SK$6<!,fR-!uTC!w#:!vR98O6S<3!%04AVQ5yQ<0!%-0'!w#YQ!v+L!,V/$!%1L$t!w$&4KO2S<4O3!,YR&!#FV'<5O3!%1}+!vX,gO3Q9V!vX8!%5UE!tL%mQ<5!sh-!%0uX!s+$I!s+$?i2S4__p!#6]$S!~}9!#<}'4O2f5O2Q;5g03:oS<6!#4I%<7!#5]$f4!#AV'f3O2f6!#A2+Q1}f8Q1Hf5!z[&8O2Q!s^'Q1OQ1Wf6!vt&9!vl,!sv,4O2f7!sv/!#HE,4!te$!#GZ/1!#Q0-!#Q<0!%1D@?!s+$S!%B&&f?O2Q;Xf8f?!#A-'f9f@f7f>f6fEO!w3%@i2T!,sI%!,s4$Ti2U!s7&!%0,$Ui2V2z!,t0$Vi2W2H!s2%Wi2X3Hy!s\%Xi2Y2H!s2%Yi2Z2H5!s2$Zi2[2!,t6%[i2\2q!s2%\i2]2H!,tc$]i2^2H!,Zq$^i2_2H6!s2$_!sh'`2H!,oX$`!s+$0i2a1q!s1$ai2b2H!,WP$bi2c2H!,hT$ci2d2H!u6%d!tc%!s+$FQ:wg03;LS<!#FM,:uQ!#Bt-2O2S<;Q1Hf2Q;\O2S<!$mv%!s;+!#BN$<=Q;bQ<;Q<<!sA,fO2Q;gQ<;O1Q!#Aa<;if2!,zz$!-#7$!#A<$Q!#=v%1O4Q<=Q;mQ!#=$'!,\v3!#8z$!,qAG!}@'!~M$:uO2!#8M'!}59!z`&:uO2f!wt%@S<>i2e2z!s5%e!vp-XS<?O3O6Q:vQ<:Q:tQ:uQ!s9%O2!/|1$!v:'!#F`%!%iF&!#T\$:w!}`-Wf0Q:{O2S<@!,b#$H!}O%<@!#Ps%:v!#Ps2!#Pw+f0Q;1Q!xF2<>!tk$!#TQ';1!t/&A!#SV/<A!t/+Q;1!t05!t{'v!t{,<A!}r%Hf5!sh/!tT$!tq?0!vE-!tk/<A!ui1!t`';!sw9Q;HQ;KQ;LQ;MQ;NQ;OQ;PQ;QQ;RQ!#LD0Q;4Q;9Q;;Q;=Q;?Q;AQ;CQ;DQ;FQ!#PX2UQ;VQ;WQ;YQ;qQ;sQ;tQ!#B[:!#B^&g03<5S<B!#A|3yQ9GO1S<CO1S<DO2S<E!sJ0<CO2S<FQ65!#At$!%K}'6!s/&<FQ;x!#B8'O2!%LN;2yQ<DO1S<!t>$HO2S<I!sJ&;!wy$;w!tB'GO2S<JO3S<K!sH'y!s+$z!#DB$!#CS1!t?$!uR+!s|+<K!th+!u+49H!u+A!u|+<F!tP39H!#El-;{!-B+&!#E01!s;&!#E6;9IO4f1Q!#Dt~!%LF&20O2S<L!#3X&<3!#@c~!#@c4eQ<4O3S<MQ!#@K99VO3Q<L!#C}{9O6S<N!u$A6<!#C}~!#C}5e!#CL6t!#F~j!%QME!#EB&!#6i$OO3S<P!%Sa/!%NXDy!u7'P!-+W/9V!u@%<5!{k$!vpJg03<aS<Q!u^mk!,q~0!sS@<MQ5fQ<O!t|,!tAX!#H|'!#h-N!-EE=!s%96Q1Y!#haB!s$ES<RO2S<S!vDSg03=E!ud-iO2S<TQ15Q;oO1!x_-!%UUD!t;AO!zMT<S!tK,8!%V%\!#L2,J!#L8$!#L0?0Q1}Q9Zf6!#K;43Q4K!#>V-!#K8+5!#K82}f9Q1Hf6!#cY&!#Le'5!s[,6O2f8!s[0!#Bq%6!}}&U!#@-0U!#@~%7!tj$!#@+2!#\z%NQ1I!sF%NQ<9!so$O!#\v&<R!s@-;r!s_'!#HT${!sB%Hf6Q<RO!#M/@!#M;NJ!#MA7<O2Q<8f5f<f6f!$Bk+fHf4f;f3fBfCfgO>!#G2$i2f6__sat!#Lu$!-DM$T!#G9,Z!s+$[!s+$\!s+$]!s+$^!s+$_!sJ-!#L>%!s+$a!s+$b!s+$c!s+$!#L#/i2g2Hy!s2$g!s+/!vO%g03=h!-'1$Hf2g03?;O2O2S<VeQ<V!#F<%2@p+04QO1Q10Q:?!$tu&!-^^&!-R|&4\O2!s,%4S<W!sL2!$QN'S<X!sA&!-`bQ4R!y=$!-`bD4RO!-`bN!#y6<[!ss$!#y67!-`b&O3S<Y!#B7&O3f4!#vW,!-d@'p+03iO6!vY?[!vY%[!u%+!vD,!-otE!vD/Q!vDKQ!vDjZ!ss$!vDB!vA-3!#M+'!xE+Q!ynA]!v;%]O4S<Z!v>E4k!usES!usj\!ss$!us@S<[!uv05!#O;,!-fr'p+03f!y9/!|O+!u_?lQ!z;3!vx'!u[,!vx@^O2S<!u:$^!z8G!-g?-!vU`]p+04T!vU7S<]!yM96!vU/:!vU<Z!u<OnQ!wb5!#9x+<\!#9B+1WQ!vF'!#:F0p,1S!sM/!#5>&2S<^!#:o0!$1n&!sT,4?!sH2|!sH4A!sH2~!sH4D!sH1!{Q'!sH-G!sH1!#:C'!uS/!#XI'4fO2S<_!s{2!xB'!sZ0!xX,<]!v4&<6!s/%!s$'Q<6f!#>P'!z3'_O2S<`!%m{$Hf7!vz$`!s?&!s[$!%|l@4!+,X%S<aO!%{u,<!1$X$!%|lB4bp!$2j$!z93S<b!su0bO1S<cO2Q5>Q:nO1S<d!sD&:oO2S<e!%}044g!%}004g!%}034i!%}0;!#CO$!#t^G!#UW'!#tg&Q!-H<+5!#VC%O!#s_I5rf5!#s_5!#sv$!%|p/5!#sz+!sX-!s$%!#V,wj!s+$7O2Q5fQ!%we'S<fQ!#skG!tA9!#pzB!#WE$4>O2S<!#I62!#RXw!-Im$=!#p=$5fQ<!#J{'<N!%~'h!s+$9VQ6:!-X8%!#ws/S<h!t3ag!su$!-J4&S<i!suD!-Ud,!#Xl8:O6S<j!#MEi!#M?%i2h4__p!-^e$hi2i4__p!-KS$i!}2?!#4l$57!#lM$k!#8r$}f7!#f@$!#K'$!#59+6?f2!#rf$f!'E^%1WQ1Wf5!-Kl'!#L'%f4Q6?O2!%%2%5O2f>!#Kqi!#Kk%!s+$h!s+$if0Q<6Q!$1J&!#70'j!#B7$j!u9%NQ:{fBO2Q5<fB!%%b%!-Lv'!-]7$4jf9f?f!#Dn$p!#A6&^O?!wS$!%{}=j5cstr!#pr$j!s+$!%|'4Y!wR$Ff0O1!#<M0!#8x'!#<A;!sH+!#<A;!sH,!#<A:!sH,!#<A:!sH,!#<A:!tx,!#<0;!#;=-!#AbG^p+04U!#E97!#<c9!v[0!$8`'!v[<!sH+!v[<!sH,!v[;!sH,!v[;!sH,!v[;!tx,!v[<!sI+!v[K_p+04V!v[L!#@>,!v[$!-zG$f9!v['!#@$A!+AU%S<l!#?1/l!#@$Hdp+04[!#@$6m!su0mO1S<nO2Q<dQ!#?m1!#q2,!#?y%k!#?y1k!#?y4m!#?y5!#5g?!#?y7J!#?y,4O3S<o!#or0!#o,84!#@55O3S<p!&>XE3!s627Q9IO4S<q!&=70!&>N9!&?>&9L!&=d/<rO4S<s!#A3+!t13MO4S<t!sZ/!#A6]<fQ<NO7S<u!#?Av!#c3%!&=+'6Q9!/ku%S<v!#e2Hv!#A81S<w!#A;w!&>x,20O1S<x!tu%yQ5fQ!t{P!#ll%!&=Q&4JO2O3S<z!#CKK!#l\P<j!tcBz!#l2f!#j/$<y!u~+!#Am8;O6S<{!u[H!#CzC!#CMf<O6!#CD$S<|!#inkK!#C[-!#CS$!#CKE!#CQ&<kf7O2S<!/mj&:{!#=K,RO2O2S<!%Zc$Nf6!#9f+!&@G$!#:1$f;Q1NQ9Y!#hd37O2f!&+6%!#C}&6!#C}$!#jw%!&A;$1Of6!-iF06O2fA!#Cr4S=!#i$dK!#DA:S=1!#DD%NQ<^Q;rO2Q4=Q5<fEQ:!10p%!#D17mf:fBf;fxp+04T!#<S'aOB!#D3,!#D,1k!$8#$!#i$%ki2l!s7&!$6$$l!#DFS!#@L+!#=9'!#@L;!sH,!#@L:!sH,!#@L:!sH,!#@L:!#>i+!#@L;!sI+!#@LJ`p!$eB$!#@LJ!v<5:!tA%:!v<=!sH,!v<;!sH,!v<;!sH,!v<;!sH+!v<=!sI+!v<Kap+04X!v<J!#\x-!v<+;!tA%;!v<'!#CeA!-DH%S=2!#Bn-=2!#CeHfp+04]!#Ce5=3!su03O1S=4!#CeIm!#Ce1m!#Ce4o!#CeW!#B`I9MO4S=5!#BNR9IO4!&ZT0!#AyD!#AZD!#@&~1AQ4I!wu%6!#?zY=6!$/|&T!$4s&1O2O3S=7O3S=8!#@0~!#@0==8!#@0l=6!#]R'!#?m0!#>>~!#>>L<}Q!#=s'!&Wd$=9!#=v$1Wf7!#vE$f6!#6M0!#>+$1Wf8!sF&7!sB$!#>:28!#>:$S=:O2Q!#=N~S=;!#=N'4?!#=N$!~M%!#5,&!#Z`$G!$xw+!#z#+!#=h8of:fDf;fvp!$wO&ap+04c!#=h<!#=]$!#=R[|!#6~3!#9r:!sH,!#9r:!sH,!#9r:!sH+!#9r<!sI+!#o=0cO!#9?5!u=5<!sd%<!u==!sH,!u=;!sH,!u=;!sH+!u==!sI+!#<1Jcp+04Z!#<1G!#<//!up'=!t?%=!up'!#</A!+kz%S=<!#;8/<!#</Hhp+04_!#</6=!su0=O1S=>!#</Io!#</1o!#</351!#</n!#;r$!#VS1<qO4S=?!#<&,!#W$$!#W<'=@!#;f~!#;fg6Q46!wT%A!#;fZAQ!#;P$B!#;P~!#;P>B!#;PmA!#;P~!#;PAQ!#8r-A!#OB%@Q5<f!0DI+!#8dB51f:fFf;ftp!%/1&cp+04e!#8d{~!#3[3!#6':!sH,!#6':!sH+!#6'<!sI+!#8B0n!#5P4!tq5>!sb%>!tq=!sH,!tq;!sH+!tq=!sI+!#7vJep+04\!#7vE!#7t/!uL'!#t=$f?!uL'!#7tA!+RL%S=C!#6}/C!#7tHj!#?N$!#7t5D!su0DO1S=E!#7tH!#7Q%!#7t'51!#7t43!#L}orf7Q<t!#7_2=?!#L?~!#L?h47O2S=F!#7RZF!#L:24I!x2$3S=G!#7e~!#7e>G!#7emF!#7e~!#7eND!#7e%BQ5<fK!$C:,A!#7e@3f:fHf;f!}a$Z!~{+g!#7ez!#5P'!#3L+!#5P:!sH+!#5P<!sI+!#5P/=4!#4u2!tM5@!s`%@!tM=!sH+!tM=!sI+!#6wJgp+04^!#6wC!#6u-!u$+A!t;%A!u$'!#6uAa!#5~&H!#5~/H!#6uHl!#=_$!#6u5I!su0IO1S=J!#6uI3!#6u13!#6u45!#\tu!s+-9I!$9|/!#\}-3!s>:1Q!#G|~!#G|i;O2S=K!#7KZK!#7K%!ss&:O2!$]v&`!#7S&L!#7S~!#7S>L!#7SmK!#\d~!#\dl!#\[1f6!wN%!#4x,!#\[/f7!sF&!#\[&!#\J~B!$85,NQ4G!#9l%FQ5<f!%Uq-:!#9l@5f:fJf;fpp!$8'&gp+04i!#9lz!#7{'!#6C'!#7{<!sI+!#9J0>!#7H0!t%5B!s^%B!t%>!sI+!#8~Jip+04`!#8~A!#8|-!t\+C!t9%C!t\'!#8|A!0>\&=M!#8,/M!#8|Hn!#>v$!#8|5N!su0!39-$!#8yF5!#8y15!#8y47!#Hps!#8x/J!'HX:!#ny39Nf4Q<r!#ng~!#ngw1:!wj%O!#9-ZO!'HA,A!%XH$=PO!#nk%Q!#9$~!#9$>Q!#9$mO!#IU~!#IUC!$&X,_!#6g%HQ5<fOQ4!2I{/!#6`67f:fLf;f!}Q$^!#3R'k!#IN{!#5;'!#4$'!#6>0E!#4`-!s]6D!s]%D!#5rKkp+04b!#5r?!#Gn/!t8+E!t8%E!to2J!s]&!#6$Ae!#51&R!#51/R!#6$G50!#;2$!#6$5S!su0S!#6$K7!#6$17!#6$49!#6$W!s%2!%4J>HO1S=T!u%$!$C,1!$Bd-<o!$[w1!sx7=T!sk,IQ<E!$C?7!$C<M9Mf<!#7b/<!sU8<!'Y{%:O2!sJ-9K!sc1!$$D4!sk89!sk$4!sJ1!s@$<O2f6!#9M,!ti12!t&7!s^$;O2!sR/!s23!sP-8!sP1!$Deb!$<`9>!0A%0!#:]~!#:];!#9a$S=U!#:]ZU!$&=&2O2S=V!%0}L!#:PQ!vb:?O6!u`B!tu+x!uo-6Q1g!~{%gO3S=W!$`\%!#;6h!']i'!u&:@O6!v>G!uMA!'am-6Q!$HQ%=X!tI'!t&`!vQ%VQ=X!%;u-9SQ9PO3S=Y!t3g=YQ9QQ=W!srJ!$G&~!$G&+A!$G&&!s$1!#@,di2m4__x8!s4$mi2n4__x9!s4$ni2o5__x1!%O`$oi2p!s5$!0I}$pi2q!s5$!$vO$q!s+$!$GvX!s%2}Q<k!$$S$}Q!$H&$!$%'+!$dV,f<!#qs-f<f!16E%!#SJ%!1:O%!sC%9f:O2S=Z!$1%5=O2f!$'7%NQ1I!sz%!'b{&=f>O2Q=ZO!'c7,:!$+V$W!tN%O3!t6%!t4$!$Hu$8O2!$?m$Nf8Q1Of9!$Hu09O2fI!#Tl=!s+G!#U8Nm!s+$n!s+$o!s+$p!s+$q!#UVDO!#Em%NQ5<fQ!#B+,!'d_358p+04o!#A00S=[!#Cj1=[!#CI$!'d>%!'dt&4oO!'dt74!+]#'!#G,99f:fNf;fop!19/&ap!'J|%!$Fu$kp+04mOJ!#G<o<6!#ES&n!0eh&!|1%Yf0O1n20!s<'2110!s3&!sF?1!sFS1!sF~!sFZQ<6ei2r3Hin!vN$r!s+/i2s4BAN!vn%s!sq$rQ2ZQ:pO1e!s5$g!s+$Pp+01cf1fjO;i2t3_H!'nR$t!s+$_!0i~&!tN+!0i~'!wc%i2u3_H!$qC$u!sSEv3_H!$q~$v!sSEw3_H!#5@$w!sSEx3_H!#5|$x!sSEy3_H!s3%y!sSEz2_!#7k$z!sR?!%<`${3RA!'qn${i2|3RA!'r1$|!s`+0!t4;}3RA!w@%}!sSE~3RA!w:%~!sSD303RA!w:$30!ucD313RA!w:$31!sSE23RA!w:$32!sSE33RA!s3$33!vfD345SZmem!sU$4Q:A!&=r-!'=C&p!0>r$S=\!%/'/!&=7%Q4{!'46+=!-&P]=!-&PB!tc'!'Ll%!tb%]!s0$Q9zO<S=^!sw$!'4?EZO8S=_!'=SC!sQ%5S=`!t#$!'4E0\!'=\=S=aQ!'4H$!'<{-!su%4S=b!'=%3=]O4S=cO2S=dO2S=eO2S=fO2S=gO2g03@U!ur+WQ=\p+03Mf:f6f2Q1>!#do1Q!3d,+!#dq%g03B=p!',t1!y3$!{p%F!s+$1f0O9Q4{Q=^Q=gf1!s1$_Q=fg03Cd!tN,p!'Ml+!1Fg%3SQ9{p!'hv'p!0DE%!,<c$gp+02fp!/7:&6p!']C&Pp+03Of>f}OD!t:$`Q=efi!s1$aQ=dg03EJ!tEM!'^?$!'yb$!tG-f}O?!sy$bQ=cfhg03G3!s{+]!t$+U!t$>L!t,/fhO>!#QS&O4O4i354SS!%pn$35!s@/!sF'64HDI!}H%6i375Hrod!s5%7!#3[11!~+582G!sR%8!sR'1!sR<94Hag!sT%9!~Y21!~Y28i3:2Ho!u'$:i3;3_H7!s_$;i3<3Kao!s3$<!tnE=4Kout!sT$=!sTE>3_H6!sS$>!to?!zQ+t!sLHu!sLHv!sLHw!sLHx!sLHy!sLHz!wqBFi3?3HKO!vU$?i3@6HHEAP'!s6$@!w:EA2Hk!sR$A!sREB3Hgr!sS$B!z,+!u2:i3C5HROM!tV%C!uaCi3D4Hrod!sT$D!sTEE3Hag!sS$E!sSEF3Hf!u,%F!sSEG2!#<g%G!sREH3A!#P0$3H!sSEI4HAF!v,%I!sTEJ3HZ!sS%J!sSEK3Hms!sS$K!yjH2!sL7!sO%!sL-3!sL=i3L1e!~|$Li3M4HW3'!s4$Mi3N4ALo9!s4$Ni3O4HW2!sB%Oi3P6HLIVE!s6%Pi3Q5HL!v2$213Qi3R3HFc!u=$Ri3S3HA!s3%S!zW?212!#To$zi3T3Hsp!sY$T!|CEU3Hol!sS$Ui3V3H!#5&%V!{lEW4E!#5&&W!sTEX3Ein!sS$X!x7EY2Lh!sR$Y!sREZ2L!uc%Z!sRE[2Lw!sR$[!y6Ht!uMC!s+$u!sLHv!sLHw!sLH!#6V~!#6V5\4Elb!|f%\i3]3Eh!s3%]!xdE^3Ew!sS%^!sSE_2HR!sR$_!sRE`2HB!sR$`!sR'10!u6;a3HW5!sS$ai3b3HW4!s3$bi3c3HW!#KR$ci3d3HW!#5I$di3e4HRWS!s4$ei3f2P!#Jw$fi3g2P!sL%gi3h3P!#^J$3hi3i3P!#5\%ii3j2P!t4%ji3k5!~M$!s5$ki3l4HLA!wC$3li3m4HTOP!s4$mi3n5HA!s5'ni3o4HAF!v2%oi3p5HHEA!sC%pi3q3HSW!s3$qi3r3HR!#;B$ri3s3HTT!s3$si3t5HSAF!tL%ti3u3H!tK&ui3v3HDI!s3$vi3w3HFK!s3$wi3x4Hre!~;%xi3y3HK!#43$yi3z4HK1!#@,$zi3{3HK!ul%{i3|2LZ!s2$|i3}1X!s1$}pB012Qi3~2m!vJ%~i404reg!y/$40i412L!x;$41i422s!tE$42i431L!s1$3i443ra'!s3$4i454!uH'45i461f!s1$6i472!tu%47i485entry!s5$8o").
Qed.

End Walk.
End FXG.
