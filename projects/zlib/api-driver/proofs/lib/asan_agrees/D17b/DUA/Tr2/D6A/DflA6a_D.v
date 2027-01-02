(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 e16ed2cc47b4005bcc0a60fc9c208dfa *)
(*                    (ASan deflate() G4, footprint form): block_done's _tr_align call at the kit's DI level (call_taA: DeflKitF6a.call_bits6aF's proof over TrAlignApi6a.tr_align_run6aF; U's Defl6u_E8.call_ta), with _tr_align's keeps (ta_keepsA). Kit: DflA6a_1's (               ). *)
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
Ltac2 kr_t_DflA6a_D () := KReplay.lz_vm "#$faI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!u>25Logic3and00C9!t@T2E17BitsLib2BR!u%g6Segs6a8s6a_segs!z>>Z!yqI1!warFdC56Stdlib6ZArith6BinInt1Z3mulC!zer>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#8p;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8\hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA6a!~=q6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#KaB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_in!w2g:!w2&A6a6dka_frK!#QJ;!xKr;BR_st_fram!#F#34Znat5Nat2Z9is_nonneg!xR<>pow_po!sN'!#IY74True00!sj<:pow!sf&K!#JA:1!#Vv;:comparison!t2>7!sL%eK!#We@2I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@!vP7!sD,!vB75Tauto8GFormula08I!uiC7!sQ'0C!su;5eKind!#]3<uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#J5<!ur%!t[F4!t[I3!wK<8B!uq&C!zZ@CZ!sT$Checker_sou!x$?bool!#eU-!sF81!t@A=!t@0C!zp<4find!vGE3!#R;qapart_ij!tg6;ZifyClasses;rew_iff_rev!#C'2Peano2lt!siB5mkrelI!#PP?0!#8`=6inj_lt!~p@1!#V=YFillWinMem5!v/$!uY,5Lists7ListDef3nth!yE=pro!#fAX3D6S@!#Ia,_free:zr_!#A?$sK!tAA1!#HI_Acells_write_other!#49E5!sJF3!{4E!#3cE7!~xI!#6>F6!#a<8or!#7D7!#;A75!sOK7!#CraA!#U2,!#Ac%!swa8zsl_SIZE!#Mz78eq_ind_r!sD86!sD%!#aT<to_na!#LJs9!#LJ$p!#G_[TreesRodBtrees_rod_clear_wr!#Glg!t-'6a3R!#THZ7RomRead<wr_ok_!#d4^!sq':!sq%reflC!#yT?;bv_unsigned!#I\qrom!sL%!#WXa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#\#s7zrh_img!#5yE2!#5y75False!#:y[3DS68ds6!#4,$!#;ei3ZRFC>!vHe8DflA6a_D3FXG4Walk=!z#%!#kd$D!xD`=!#]m$!zy'!#p+UStoreOk<!tb&growsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#V+q4AF6a!u>V5Hoare6ret_ok!#8ve9SendModel4BINV!#_<sds!#[D&!t%f5T!s<$tr_alig!#Z_g7Tr!#j5$FB_FRAME!w\X8PropExec4getrK!$3PC1!#Xr7!#YZ$1!#9a@4BvWf!#|t9x00I!|tU4LibA5ExecF7mstepsF00!u{`mks!#j6g!$/f%7s6a_ro!#pcY9!#zq$Tac6reg!#a-i<TrAlign!yR$9TA_CLOB6a!#R@A2!#3Kq7Fbits!#Ag[!$4[%6BR!#e&]!#fe&;d!#vBk:dsl_arrays!#58fTreeM!s0$tree_len!toc9dsl_pendA!sob8d!#Jj&!y/q!#lg%s_amemC;!t&a7!#M_%8amem_rng!#F`p5dsh_K!#kSvhi!uqk:HIGHMEM_LO!#BU^Slow6_1_free6wf_lb!#Ezg8RtCellsA9rt_c!s0$!uodShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!#Cy2rwin!#Um75proj1!w,k9shbase_ok!w3j6uar_on!{`WLib4Step8rw!zX%!{Vp8A_UARGOTI!tiY5!sm$4cell00K!sje!#CAA7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#6J$!|doF6a8dkf_ope!z]W!#Fx,3!#:vjCalleeF6a<win_shad!#;yuBRH_d!#C|`3BRH!#TA_;!#ZU,!so`A!#[F-late!#b2m!#OB$call!#fz[!#=T14_free7BR_self!xFrUBT!xFX!#O%-rng_sub!|uswsr_shz!#C/g!#MT/<A6A_TR_ALIGN!$\f=N00!#6]@5bv_eq!xPoback!#^Yx9ta_keepsA!$`Xr5cstrm!#|[3!#Uy+!$3Mq8RZ!sK%!~b`<disj!#f6n!#BV,8AF!sL%".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrAlignApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrAlign6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_4_free Defl6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import MemFill.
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
  ltac2:(KReplay.run1z (kr_t_DflA6a_D ()) [] "#'nKp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006LS1@f4f3f2O<g007cS1Ag008>S1Bg009?S1Cg00:SS1D!uN5;1S1E!s4$!s++!s//!s5+!s8%!ux&FO1!s$1S1G!s,%H!s@5IQ!tF4!s~'!sT6J!sT:!s/+G!sZ3!s^%Kg00;V!vI>O6S1L!vo1g00<gS1Mg00=DS1N!sW$O1!tP$!xS$OO2S1Pf4f3O;Q!vt$>cS1Q!wcJQ1@f5f4g00@4S1Rf3!xM$ANS1S!s2&BfS1T!s2&D>S1Uf3O1O?!t9%EVS1VQ!y6$F0S1Wf3O1Q1W!ts&O3Q1AQ!sG'GJS1X!sG%X!sG-VQ1=Q1N!s?%!uU'O3O2O2O2g00HgS1Yg00ICS1Z!u-$Q1@O2S1[f3O2Q!sB%`S1\!u<$J=S1]g00J]S1^Q1:f3O2O1O2!s_$O2Q!ztLQ1@g00K=S1_f8g00L?S1`f5O1f4O3Q1_f7Q!s6,f6O<!|J%!s+%f0Q1BQ1CQ1IQ1JQ1KQ!xE3Q1Pf6f5!wy$Q!wtP8f7Q1Rf6O1Q1S!s,%T!s,%Uf6!w`&!vt'W!s?%!wV6Q1X!sB%!wQ76!wQ7!twT9f8Q1Rf7!tw%!s,$T!s,%Uf7!tw47!tw>7!tw;7!tw5Q1YQ1[f7!s0&\f8Q1]Q!xz%7!xz]Q1_f<Q1`f9O1f8!xp%;!s6-f:!xp5!vKO;f:Q1Rf9!vK%!s,$T!s,%Uf9!vK4:!vK>:!vK;:!vK<:!vK+;!vK,:!vK0g00MC!uFC5flushp,2ra!uS/p,2HHO<g00NZ!si%O1f4!v>Q@f?Q1Rf>!v>%!s,$T!s,%Uf>!#4>+P3S1aQ1Cf@g00Q6S1bp,1pO!#6,$!#4r$R>S1cg00R]S1d!s8$S<S1e!vC$Rf?O1!uc$TNS1f!s:/O7!w+$!t'+U`S1g!t'-2!#9o'hQ1c!s%$d!s6%iQ!t+&S!sp%Q!t#&S!t#9VfS1j!t#'hQ!se,T!se1T!se-g00WlS1k!sj'Y7S1l!sj%!vn&1SQ1U!sX$6!sV%Z=S1m!sV$!sH$!sD'4!sD%[FS1n!sA23!sA%\bS1o!x$NAf@!sh'<g00^7S!sQ$ds!vy&!v#&!uG&!sQ'5!#3{$!#4%&!}`RBQ1`f?O1f>!}`%A!s6-f@O<f0!w7&BQ!y83!x$'!w<'RfA!w</!s5&!w{/CQ!xw,!wv/SfB!x]1B!s`6!xX:!s`0T!s`0k!s`&!xN7B!xN&Q!xI%C!x-+B!xI&Q1n!s<2!#3C$!x?ODfC!sc'<Q!x:-B!x:%!s,$!u%$!sL'!x:2!ut'D!vV<C!vV1C!vV3D!vV<!s`0T!s`0k!s`&!vV7C!vV1D!v@+C!vV-!s<1!vVUEfD!sc'!vV0C!vV%!s,$!u%$!sL'5!{h^FQ1`fCO1fB!{h%E!s6-fD!{h-F!wL<E!wL1E!wL3G!wL<F!wL1F!wL3G!wL9F!wL1G!w6+F!wL-!s<1!wLUHfG!sc'!wL0F!wL%!s,$!u%$!sL'5!zz7H!ur<G!ur1G!ur3H!ur9G!ur1H!u\+G!ur-!s<1!urUIfH!sc'!ur0G!ur%!s,$!u%$!sL'5!z>\JQ1`fGO1fF!z>%I!s6-fH!z>-J!vh<I!vh1I!vh3K!vh9J!vh1K!vR+J!vh-!s<1!vhULfK!sc'!vh0J!vh%!s,$T!s,%!sL%5!yZ0!u6$L!u69K!u61L!tx+K!u6-!s<1!u6UMfL!sc'!u60K!u6%!s,$T!s,%!sL%5!xvZNQ1`fKO1fJ!xv%M!s6-fL!xv%!v+$N!v+9M!v+1O!un+N!v+-!s<1!v+UPfO!sc'!v+0N!v+%!s,$T!s,%!sL%5!x:-!tf$P!tP+O!tf-!s<1!tfUQfP!sc'!tf0O!tf%!s,$T!s,%!sL%5!wjXRQ1`fOO1fN!wj%Q!s6-fP!wj%!u\$R!uF+Q!u\-S!s<+R!u\XTfS!sc'!u\0R!u\%!s,$T!s,%!sL%5!wB+nfT!tK+S!tKXUfT!sc'!tK0S!tK%!s,$T!s,%!sL%5!w#VVQ1`fSO1fR!w#%U!s6-fT!w#%nfV!uA+U!uAXXfWQ1UfV!uA3V!uA%!s,$T!s,%!sL%5!vd&!t3OYfXQ1UfW!t33W!t3%!s,$T!s,%!sL%5!vLTZQ1`fWO1fV!vL%Y!s6-fX!vL%!u%O[fZQ1UfY!u%%Ag00_IS1qf[O1Q1A!so%!s3&g00``S1rg00agS1s!t{CUfZO1O8f\f[O!#M5%c9S1tf[Q!#]B%p,1KO2S1u!s/$3Q19g00d=S1vQ1VQ1;!u8%f0O1g00dVS1wQ!#eb$xO3O1S1yQ!sP'f]f1O1Q!s?%!#Vc$i201xpB1120!#4?&!wX,!uH$S!s,%T!s,%Uf[!wXX^Q1`f[O1fZ!wX%]!s6-f\!#XG&f0Q1qf]!vt/^!s3$Q1rQ!vjG]!vj$_f^!{c&tf^Q!vW-Q!v'/`!v'4!u~1!tP'_!tPP^!tP$`f_!tP+_!tP<a!tP>!wN/!tP$S!s,%T!s,%Uf_!wNXbQ1`f_O1!v@%_fa!s6-f`!wN,!ur&a!urPa!ur$cfb!ur+b!ur<d!ur@!tALb!tA$dfc!tA+c!tA<e!tA<!w3/c!w3%!s,$T!s,%Ufc!w3XfQ1`fcO1!v/%_fe!s6-fd!{[/!ucId!uc$ffe!uc+f!uc<h!uc>!sa$g!sa<i!sa:!vD/g!vD%!s,$T!s,%Ufg!vDXjQ1`fgO1ff!vD%i!s6-fh!vD/tfi!u'<l!u'Fj!u'%!s,$T!s,%UfjO1O5f!sN0k!sN%!s,$T!s,%Ufk!uS%!#dU'!#Zz&l!#K&$MQ1h!#e#,2S1z!wl&!sU/S!sU'!#eP7!#K}&!sJ&X!sJ2g00e8S1{g00fFS1|Q1U!sQ$1Q!s2$!sT'1S1}!s}0\!#eh&=g00g_S1~!s`+O2O1S20g00i:S21!s>+S2!}=$!s`,Q!s[$!t1+O2S23O1S24Q!s\$!tJ,25O2S26!tO&Yg00jWS27Q!sw%YQ24Q!#6a&!#J-YoQ1`flO1fk!yF%n!s6-fm!#=s$!wi1n!vn%!wW9o!wWFo!wW9Q1{!wA%!sG$1Q!w><!v\%!sL%!w9%8!vV%!s9%S29O2Q!vS,Q27Q!s9$!vN&8!vN1!u94p!u9Fp!u9Cp!u9Hp!u9,:!u9&!s9$S2;!u95;!u9,:!x_^sQ1`fpO1fo!x_%r!s6-fq!x_5Sfr!v/Fs!v/Cs!v/Hs!v/,<!v/&!{o&=!v/5=!v/,<!x@>Tft!tkCt!tkHt!tk,>!tk&!s9$S2?!tk5?!tk,>!wr\wQ1`ftO1fs!wr%v!s6-fu!wr5Tfv!uaCw!uaHw!ua,@!ua&!s9$S2A!ua5A!ua,@!wL3!tE'x!tEHx!tE,B!tE&!s9$S2C!tE5C!tE,B!v~Z{Q1`fxO1fw!v~%z!s6-fy!v~+!u;'z!u;H{!u;,D!u;&!s9$S2E!u;5E!u;,D!z~4!t%4|!t%,F!t%&!s9$S2G!t%5G!t%,F!v<Wp+01@Q1`f|O1f{!v?%~!s6-f}!z?/!tz4~!tz'!tw&!s6&!tt31Q1U!t8$!sE&!u$%!#;o1!sF,!s&$2!sf6A!sfBA!sf,!v#WDQ1`!sm&!t\%3!s?&C!s?4p+01B!v9%!tq1C!tqBD!tq,g00k5!tsC!#}t@!vB$AQ1Yp,1K!sF$O2S2H!s7$2spg00lPS2IQ1hQ1D!$6x0!$6r'2JO1S2K!s2%LO1S2MO2S2NO2S2OO2S2P!t4+Q27p,1S!uU%1\p,1S!$6S3!$8A4E!#}>,2QO1S2R!u{$!s$32Q2NO2O2S2S!t@%g00lmS2TQ27!#y$'O2S2U!tM%!#y<,zO2S2V!sf$S2WO2S2X!u'/!#p|'O2S2Y!sd'g!sd0Z!sd&[O2S2\!sd1j!sd,]!sd'!#j^'!#FE$!#73'2S2^O2S2_!sv&`O2S2a!sv/g00mIS2!uG+!sx&!s7'Q1PO2S2c!v++d!t[1l!t[,e!t['!s:&!wS32J!v},S2f!w$&S2gO2S2h!tb2nVS2i!z9$!t'%j!tf'!s;'Q26O2S2k!sk&lO2S2m!sh/o\S2n!sh-oQ2T!sh$!s;'!#:a&}O2S2p!t]+qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2y!~s%2PQ2y!~>WI!}}&F!}}%E!~>+H!s?4p+01G!~>$!t<&AQ2SQ2x!tEWM!t+&J!t+%I!tE+L!s?4p+01K!tE%!t<%AQ2XQ2w!tEWQ!t+&N!t+%M!tE+P!s?4p+01O!tE%!t<%AQ2\Q2v!tEWU!t+&R!t+%Q!tE+T!s?4p+01S!tE%!t<%AQ2aQ2u!tEWY!t+&V!t+%U!tE+X!s?4p+01W!tE%!t<%AQ2dQ2t!tEW]!t+&Z!t+%Y!tE+\!s?4p+01[!tE%!t<%AQ2hQ2s!tEWa!t+&^!t+%]!tE+`!s?4p+01_!tE%!t<%AQ2mQ2r!tEWe!t+&b!t+%a!tE+d!s?4p+01c!tE%mQ2rg010a!#;2]AO<Q2T!s3$1KO2g0127S2z!$C7E!tp&h!tp&f!tp%eO3S2{p+01g!$CTS!#;76!#:v$|O1S2}!#6r-~!tM&i!tM530Q2{Q1R!tS%1Q1S!s0+T!s0+U!s0&O?S3!#b6$!#Bh$W!sH+!$?78!sE+!$?:5!sB+!$?=0S32!vw%R!wnX2~p,2HH!w2$!t0$!ue$!uc$p+01ag013lS33!#AG2g!#>:$S34O1S35!#;+&]Q34!s>%6Q!s[&:!v_%2S37O1S38!sQ-!s7$9O2S3:Q33Q23O1S3;!sG&24O2S3<g014QS3=Q1hQ2MO2S3>Q!#?B%hO2S3?!sU'MO2!s?&2NO2!#^X$S3@!s/'!#<w'!s\$Bg0159S3Cg015US3D!t,%f1O3pB0000i212HapB0121S3EQ3BQ3C!t9'!t-+pB1!sF$Ff1g0169S3Gg016Sg0179!t<'O2Q3?eS3HO1S3IQ3@!vg$=Q1=g017ZS3Jg018:S3Kg018fS3Lg019RS3M!sI%:;S3N!sW$iO2S3OQ!s?$Q!s:&!$A2%2S3P!s9'dO2S3QO3S3RO3S3Sg01:dS3T!y>$;PS3UQ3KO1O3S3VQ1>!s3$g01<0S3W!tA%<NS3XQ1=f!yw$Yf1Q!s5%3O2S3ZO4S3[g01<lS3\Q1=!sd$=JS3]g01=nS3^!s;'>YS3_g01?8S3`Q3`g01?XS3ag01@8S3bQ!sQ&Q3_Q!sG$Q!sB%\S3c!tX%AGS3dQ1=Q2~O2S3eg01AjS3fg01BQS3g!ug$!#E~%2S3hO4g01C4S3iO7S3jQ1wQ3`O1Q3]!t:7Q!tQ9Q!tL'CTS3k!w3$!t7%!uv$lQ3!~g$mg01D7S3n!sD'E!tU+oO4Q3iO7!tM,!t6>Q!t1&lQ3hO3S3pQ3nQ!si+S3qO8O8g01D^!sj,aO2S3rg01E@f0f2Q!z6$F2S3sg01FRS3tO2Q1VQ!s6$G2f0f!zE$tO3dg01G!~&$27f1O3O4S3ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|,$5i264__x2!s4$6i274__x3!s4$7!{Q+!}Q$~f!#G^&Zf1!x@$!$VU%Q1Zf!s2$f4!|i-!|o'5!s+$6!s+$7f0p+01m!#MP'f7p+01bO5i287__arith!tt$8i296__sat5!s6$9i2:!s6%4!s6$:!s<';5cstr1!s5$;i2<!s5$0!s5$<i2=4cstr!s4$=!tx$u!#4~%eQ35Q36Q38Q3:Q3;Q3<Q3>Q3AQ3EQ3FQ!~I1Q!}'&!|~'Q3[Q!|K&!zZZH=S3v!yO0w!yO2x!z=,xO8Q3rQ3u!xP%!xD%!x;%!x3%!x'%!w{3!$Q_$0f!{;$yf!#iP%1\f1f2!x'%S3z!wp>,2sp!#ST&:p+01lO2O1S3{!x2%+01aO!wT%8!wT%!w`/!wW%!wN%!wF%OCQ2zQ31Q32Q2z!$:s$Q2{!$JvD!#:P&!$Jy+!s8+!$BD,!sq$!$C#8!sg4!s8,O7S3|!sj1!$<S8!sj4T!sj0}!sj$k!sj'!$7G5!sU'6S3~!sS$m!sS%!sJ$!sF-4S40!sF$n!sC63S4!#?x$!$+EK2~Q!#A'%!sk+<S4!#yA-!s=&!#ABA5S43O2S44O2S45O2S46O2S47O2S48O2g01H`S49!#@U^Q1dQ1ig01J7S4:g01JbS4;!s<%O2Q3?g01K:S4<g01K_S4!{K$4;Q1]Q2Tg01L>S4>Q1dQ27Q3GQ1=Q2!tm$?!x6$h!s:&1hO2S4@O<!~`H!~W2g01L`S4A!~7&!~a'!#8n?d!tX,BQ3f!s7&!tU%C!#9a&!~=:Q3?f0!|qN4Q4:!v1$i!$YQ&!s%2iO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4J!#Bi$!#]U+4O1S4KO1S4LO2S4MQ4<Q!wC1Q4>!w&&4@Q4JQ4L!w3&!sX%N!w3YQ!w-P4C!v{,!tE%O!v{C4M!v{QO@g01M>S4Pg01NES4Qg01Na!x=$=O2S4RQ1dg01OA!#;#$1S!{J'!{j-O6S4Sg01PTS4T!sa%Q27Q27O4S4UO4S4VQ4QQ4RQ1iQ4SQ4UO4!|n$Q4S4WQ1Cp!#LI$!#64Fh!#643!s8$p!#JI/VQ!#J?4h!#J?%4XO1S4Y!#Il+!s7%ZO2S4[!#JB/gO2S4\O1S4]!sT-\!sl%^!xay!|X&D!#C@&4_Q3nQ4_!xfC1Y!vT,!sc'!xxCS4`!x{/S4aQ4YQ4[Q4]Q!uV=p-0Q!#>}6XQ1=f!u%$b!#?/Ag01RCS4c!#?KSQ!#3t%l!v+&g01RgS4d!sX7f3O6S4e!#FqJ4BQ3n!t$,S4f!#@/Bi2>4__p!#EJ$>!v4&1A!#OY$f0O2!#E2&27!v5%g!#?~3>f0Q2W!{^+fNO3!wxA!wu/!wrC=!#5E&7O1S4hO2S4iQ!#QT'4h!#QT+IQ1h!s7$S4j!#Q_'4k!s/'l!#Pz%!#QJ$4h!#QJ+!#QD%4m!#QD/!sk,!#QD%4nQ3IQ4kf4Q3HO1S4o!y],!s%%!#O]+Q3W!s7$!s+%Zf2!|M'O4f!|Y+O4S4p!#F+B!yv:!yD:5O6S4q!}RB!#F\%g01SKS4rQ!#7I%!#N'$4O2S4sO3S4tO3Q3ng01SnS4u!sL&11Q2L!#@}$v!y{&O7S4w!#Ow^Q3hg01TQS4xQ4t!#OIP!#Hx&!u=&_Q3hO3O3S4yQ3nQ!u,,8O3S4z!{}+{O8!#I0N!|'1!s%%Af3!#I>&!#o\$f!#zj$!#nf%4|!#\P$f!$7A%f3O2S4}O!s['!s=%!#5:$f!$tw$!z00!#Iq7!|},U!#^%+!#9N-2!#x<%!}A'QfrO6!}C%i2?!#Ne$7!s6$?!}S5i2@!sH%!sX%@!sN-!}iPI!{~4JQ3KQ3L!#YX/4DO2S4~Q3SO3Q3TO2Q!#Y6+50!|W9!s+%Yf3!|]-!s2/!sU8Z!sU;S51!s5/O4!#PH^Q3eQ3f!#WY,5O1O2S52!{64!~FP!tA@52Q!#Xt+5O2S53!t<'4q!tAE!#Y3E53Q3e!~f$!#9K+!s}+4fO8!|VWS54!y50!#Wi$2O2S5!$@n$Yf3!s5%6f4!#Wn'3!#]A$57!#S5&27!|b$58!|B2!|H>S59f0Q2O!#X4'p+01nf8fVp+01cO!|%%!#:VGS5:!{nB4iQ4lQ4mQ!#9/&Q!#9$FYf1Q51!zJE!#8f:!#8KB!yC$4KO2S5;Q3nQ!#7m,!yFawQ3nQ5;!#7eP!s[$!#7>'!ycY<!#7>6f!#7/&Q3z!#6p&f3!#6cMS5=f0Q2H!#Yb320O2O1p+021fYp+01e!#6`&!s+$?!yS:!#6L;S5>!y_B!uR,!s%-!#6R8GO2S5?!s:1FO2S5@!s:1EO2S5A!s:'OQ3PO3S5BO3O3S5CO3S5D!#7:%!t51!t&+4~Q3QO3S5E!#7d5FO3!#7f8XQ1=f4O2S5Gf2!sA67O2S5Hf7!#7J-If5!#7J-!#82'!s:&f3!sh06O2S5J!sh/O4S5KO4S5L!#IFDU8S5M!{bV!#?l$!#iH,2RO2S5N!#7B&2Q4K!#8]$OO3S5PQ5O!#6S1S5Q!#@xP!#C7'!xM$RO3S5SO3S5T!}=$P!#Bz+5U!~6aeQ3fQ5!#T`&S5V!#CqaQ4xQ5S!#;\I!v1GoQ4sO3S5W!up$N!tw+X!#;FfN!#;F+!#g#'5Y!t$+!yDW!#Eq$!#o2+!#=y@W!y=2Z!#5}$S5[!#<kRi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%Ci2D4__x!#6`$DQ!#4-6g01U\S5\!#6Z$Q1Zf5!}2%]f6O2f0!#iH'!#GC&4O2O2Q5]O2O2S5^!#>3%!~O$_!#GP%3!sQ&!sn$`!#GP'!t#&af8O2S5b!#>M%9!#>M%c!sD%dQ!tZ'f5!#H$-6O2O2!%A@,7f8O2f5O2S5e!#8W3!#?+HA!s+$B!s+$C!s+$Df0!#?8'!#Hf,!#kU%!#[>/n!#Hn06f7fnp+01ap+01bO<!#9@,!#^,<@i2E1A!s3$EQ2zQ3|Q48Q!#fad4D!#c'&dQ4D!#S`'!#bK%!$?Y$5fO2S5g!#bH9dQ27Q4?Q4DQ5f!#bH%!sX%h!#bH~!#bH'!#fE,!tE%i!|t+!#\`95g!#fEW4DQ!#ee&5f!#c\$5j!v39!v&%5h!#eU%!#eJ~!#eJ+5iQ3fQ!#e?D5j!#e?RQ4PQ!#d7'4D!#d7+Q!#d2-!#rM<h!#rM3!#d$5R!#PrF!#hddnQ!#lVD1Y!u;$h!#bgD!vH/S5k!#bd]!#bZC!#Iu;fQ!#ac/!#a6D!#Gl&l!#a1+!#Mr$!#a1&!#a#6S5mf0Q2[!xV+fJ!#a&m!#MOG!#F}1!$14%g01V6S5n!s1&_!sT$hO2S5oQ3PO3Q3QO3!#F05p!wA,!#_xDw!#A8e4s!#M?P!#D+4!#]~$5q!#MX/S5r!#]pc!#]P+f3!#]E,4}!#MTOsf0Q2Y!#]<4S!#]<,!yS'Mfn!#MZ`Q5:Q!#M]g!#LN'!#MG'!yb$Q5oQ5AO3Q!#M9$!yW'5FO3S5t!yR+!#K%CQ!#H[D!#H-hR!x~+u!t?D!#GNC!#Fna!za%!#Fn+!#FA+v!#\-WA!#F1$!#F%$!#Ey=Q5^Q!#E2+f6O3Q5bQ!#DX05`!#DL%!#D<nS5w!#D?GS!#D?,g!#D?,j!#D?T!s-$!#D:$}Q47!#D:fE!#D:,E!#D:+OO2S5x!#D,BEQ1O!$'\&!sX$y!#D,~!#D,6!tE%z!#A6Cx!#D,XE!#D,'1O!#D,%{!#D,9!v&$5y!#D,~!#D,4z!#D,I{!#D,`E!#D,9!$6h<h!$6h3!#D,5NQ!#AuHQ5lQ!#?q$`!tB+fF!#?q~!#?q5!#>{,!#]h-!#]6&2Q3Z!#xD0!#fYy!#[A$!#fNM!#8j,!#>uXQ!#=|$]!$Rv+!xY/!#=|&!w^'Ifj!#=|~!#=|>!#=:,!#s#5XQ1=!#Ui$|f4!#bY-}!#c''5I!#b10f1Q5K!x8E!#;u9!#`zT5!#?\%!#`i/!#?1~!#?1+3!#F#2!#=Mm!#;o1X!#;o9T!#;o,j!#;o,f!#;o_~Q46!#;ofG!#;o,G!#Y'/FO1S5~O2S60!#;wBGQ5~!#X~&!sX$1!#X~~!#X~7!tE$2!#9$B60!#;wXG!#X~+~!#;w$63!#;w9!v&$61!#;w~!#;w362!#;wH63!#;w`G!$>7/WH!#;y+!$Jw9h!$ci$!#;b+J!$KS$!s\DO6e!#<1Pg!st+f>!#<1O2ee!#<5_!#XLle!#6VI!$I0%fO2O3S64!#;~;!yH@4!#zZ1!#Y^F!#Y['f1!#j>'2fO2S65!#zN&!$Tw%!s=$!$9;2!$;v,e!wt,A!wt0!#<ET1!${</g01XYS66O2S6!$:d$eQ5:!#[[$!zH$!s7$>!s\%!s7$Q39O2S68!sS&!#=6O!#T-'5C!#yg8@Q!#yY5O3S69!#BTB!#=O$}!#y54Z!#=O[!ytG!#xT-|O2S6:Q5OO3S6;!#xD4!yxG6;!#>/~!#>//!u7%hQ3oO3S6<!tL$:!#>=2!t$X!v3$6:!#vK+h!#?<3!w8V!v?%!sr,!sSA<!wA0!#W&$!#@V\Q!#E92!#ua,3f4O2S6=f4!#ua+65Q6=!$=w$TQ2~f5!~I+!sT&>!s9+Zf6!$e[$4O2!#WS+4!~p$!sK'5a!#vP$!#WTX!#BT-!#BJ'l!#B8+!#B6,9!#3a,!#8Q<!tt%6!#3#&!s3$8!%0',O2eO>!sR$EQ2zQ40Q45!#BZfI!#BZ,I!#BZ/5O1S6?O2S6@!#BZBIQ6?!#BZ%!sX%A!#BZ~!#BZ6!tE%B!#?cC@!#BZXI!#BZ'6?!#BZ%C!#BZ9!v&$6A!#BZ~!#BZ4B!#BZIC!#BZ`I!#BZ/YaQ1{Q1}!s+$aQ1C!%#B%j!%#B%!#BW&O3!%60-!$Z16f0O2S6D!#W{$!s3%EO7i2F1!$zG$Fg01Z?!%FR'!#B~&1S6F!tK+!tH%!t7=6DQ6EO!#40$Fp+01FQ1}f\O6!se,i!se>2p!#Yi&}O2S6GO7!#ZM+j!s^A6Gp!%#k'f0!$\@5i!$\@%6HO1S6IQ!$[j'6H!s>%J!$\=/hO2S6KO1S6L!sQ-!$55$6MQ!$Z'0Q6IQ6JQ6LQ6M!#F@Dq!u@,f:!#FAO!t5A!#[LC!$[L3!$Bj+!#VM+6N!#FUZ!$TZ84O6!#<dAw!|f$!#FW54{!#;=M!#r|-Af2Q2TQ3y!#F+2!$0A,2!$QC4!#:%0>f0Q2oQ2p!wu-=!$sv/!#FBT!y>H4Q!$I66of9fWp+01d!$I6N!yIYQ5<Q!$DG;1!$DG&2fZp+01f!#^ma!tpA!#@N11=Q!#Gy95G!$\m1!$Av9!sS%J!#H>-f6!#HJ-!#HE~!#HE$!$Ah+E!$Ah&6OO3S6PQ6!#HJP!$Jx$6!#_SL!stAeQ3fQ6O!#Fs3[!#_/bQ!x55!#E`-4f5O2S6Q!s,%R!#Ec&3yQ6Q!#Ec,6!~$+!sW$!s6+Zf7!#E`$5!#E`0!~L-5O2!sW-\f6f7O2S6S!#Eu^!s+$C!#aQ/!%$:,mO2O1S6!#aK$!#3L07f8p+01bp+01cO:!|L-!#aI=i2G2Zi!s4$GQ6F!#<C$m!#>O+!%>k&g!#>O$fO3S6U!t@$!#=c,4e!sg$!#F\$1Q44!#F\fH!#F\,H!#F\-2JO1S6VO2S6W!#F\BHQ6V!#F\&!sX$X!#F\~!#F\7!tE$Y!#CeCW!#F\XH!#F\+V!#F\%Z!#F\9!v&$6X!#F\~!#F\4Y!#F\IZ!#F\`H!#w18!%V-+!#Cb24Z!v>$Q!$5B$Z[!&0O$1[;!#C^-Q27O4i2H1ipB012Hp!#bj/BQ!$v'H!#C%+l!t_,!#C%Q!#wOd!#5u%!$gB?!#;8&!#:c,S6[!#:r/!#;S6!sd0|!sd1\!sd05!#<,15Q3Z!#;cH!#DLP7O6S6]!#d>J!s/%!#<%$6O2Q52O3S6^O3S6_Q!$`tm!$yV%!#^\$KO2S6`!t#&S6a!#]Sh6`O3Q4xQ6^!t$+b!#Fw/!#<aa>!yj61Af5!#;F%0Q6>!$q|'Q58!%ON%6>Q5a!$;T'3!#<0-4!$qs:!#;nH>f0Q2jQ25Q!&$Z'!#|j%1Q!%ig3!s>%!%m9$!}>+=f^f!#[/0!#}1~!#}11!s%%!$bl8HO2S6cQ5D!#g#'!sM16c!#gC8!~?EHf9!}J-4!~<0!sU0XQ1=f9O2!sV0!s2-!$s;:!s^$8!s^=!#G]'5|f9Q5J!#GF_!$#6B!}z%!#~xo!}dE!}+-!$\Z&!#~rfi2I4__x8!s4$Ii2J4__x9!s4$JQ!yx>!#G<08O2S6d!wg$!$\Y-6SO2Q6d!#G@,!&-C&7!$[J$!%vw%!sh%Q1\f9f:O2!~6%6S!s;%YQ5c!$>R$!#GW&6!~M/7O2O2!sP'1\f8!yu$6!#GTA!#G`O!s+$D!s+$I!s+$J!#Gr$!#3'11nO1O1!#g+1!%uy3n!#3856f7fZf^p!#gM+?!#3D,!#H:=Q1nQ!#Gc43!#Gc-2Q43Q2zQ1qQ2{O!&G/+!s4$S6eQ1!&ARE2!%]f-8!%Ff$O3S6f!sd$tQ2{!&<6'S6g!&<91!#a?9f1O4!&<N5S6hO2S6iO2S6jO2g01\Ug01]g!sb$Q2{fyg01_!#^:$!s'+!%_q$g01`E!t2&!tS$AQ1Y!t;$g01aNS6kQ18!#b0$l!#Fa%lQ68!yX$of1!#XDG!#6h@!$Kn'4~Q3R!$R:,!sM2!$rJ-!$Ra6O3S6m!#w8A6[!#V=76\!#A4]!#5N@:Q!$jHL3oQ3f!#?,%6:Q5NO3S6n!#A,L!%]&_Q6nQ!%%Z7!#AAWm!#w`8!va;q!v7M3p!$V7$!v4'S6o!#vEp1AQ56Q2Tf2Q6>O2O2S6pQ55Q!#uI$!s6$q!s3$7f6O2S6r!$\_%6Qf6!|0$f6Q6R!s_%s!#6BXf0!#Vm/n!#_|%1oQ!}E%8O2!#W?'f7f9p+01cp+01d!#Az/!#O#B2i2K2Hx!u}$K!s+$0!#QCG!#cL9mf7fUp+01b!%,\O6t!tCB!#cOU1o!#cO&0fX!v7%!%$p`6uO8O5Q2zQ6eQ6jg01b8!#8c%3JQ4RQ!%ME&p+01f!tY0e!#[s$vO4Q3UQ4RO1S6wO3S6xp!#7E%p+01Yfug01cRQ!s=&p!#7M3d`!sB'O2Q6tQ6ug01el!t?%6vQ6w!s1+!%auI!$4d>!}E@l!#cM1!},?!v5$Yf0f0O2!{\%!%e>%O1!wX-!#T%B!%d?L!uK3!#oZ-!#eED3w!uKH!#3R$!#37&YQ3yQ3y!uV'!~4%f0!#@`&O2!u_MO7O9!#X\$g:S6y!ys6gQ39O4Q6wO3f0O2g01hB!}=%!#`s+!%U-3p,2HL!#=DB!#Pd5!#<?C!#VH2!#<8$f!sU95!#<n$!%?WO!#K69!#<zV!#UJ%}O2S6z!#=,Zz!%/7+2RO1!$<m${!#:+'g01i[!sr7O5!#=W~!#=W${!#=Wsz!sr3!wU:6oQ6]!$4>b!s+$!#X&65\Q6pg01j?S6|O2Q55Q6qQ6r!s?$sf9!#lS_>f0Q5!&=5$Yp,1Sf7!#=[$7!&?v%g01j\S6}O!#yK$!sQ'!%%7+!sV+2V!sH2g!sH4Z!sH2j!sH4_!sH12!t45c!sj2l!sH367!sj2!#MK'!sk,k!sI$6|O2!s$/Q!#o9%f7!#?E+6!#o7TQ!#4g3!#LY&4!#5#2,1SQ6}!s>4!&Bh/!sC5g!sC?!$`G&2^!sC5!&AI-!s`5!&A'&66!s`6!&@C-!#6}$!s$1f1O2eQ6yg01k`p!%e9>!sP$O:!#BU-O8Q2zQ6fQ6iQ19Q1vQ6y!#PnJhO1O8Q6lO2O1g01llp!#j?&jp+01k!#PR+f1fsf1f0O2O6!#C{/6fe!tN$gQ6hg01nP!sW$!w{&!&3o1fmO6!#Qd$g01o[!t;,!t60n!t6&5!u\04!#\R%42efk!s4'!#\f&!&25$!#NH$!&9AO30!#Az%gO<ei2L3HFK!zG$Li2M3HIN!tL$Mi2N4HOUT!s4$N!tn%n20010!s#$12!s/&i2O1H!sK$Oi2P5Hstrm!s5$P!sZ+1!sZ3!sU'Q3HP!#4v$Q!sSER3HHD!s3$R!sSES3HPV!s3$S!sSET2HW!s2$T!sREU2HS!s2$U!sREV3Hsp!s3$V!sS?2!sS$W3Hol!sS$Wi2X3Hao!s3$X!w@=!t5'Y4Eout!s4$Y!sTEZ3Ein!s3$Z!u8E[2Lh!s2$[!sRE\2L!uc%\!sRE]2Lw!s2$]!v7E^2H!#b$$^i2_3HGR!s3$_i2`2MF!s2$`!t?Ea3HAG!s3$a!sSEb3HR!z$%b!sSEc3HR!tn%c!sSC!wcEd2Z!xe%d!sRC!s+$G!sxEe2Zs!s2$e!sREf2C!x\%f!umEg2C!x\%g!sREh2C!x\%h!x\Ei3HRL!s3$ii2j3Ha!%m~$ji2k3Ha!sy%ki2l3HS!&4H$li2m2H!y'%m!uZEn2H!#3x$!#6q%n21!sR<o2b!vZ%!wZ%Fi2p1X!s1$pi2q1!#5=$qi2r2m!tt%ro").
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



(** * What _tr_align keeps *)
Lemma ta_keepsA : forall X,
  ds_window (tr_align X) = ds_window X /\ ds_prev (tr_align X) = ds_prev X /\ ds_head (tr_align X) = ds_head X
  /\ ds_strm (tr_align X) = ds_strm X /\ ds_w_size (tr_align X) = ds_w_size X
  /\ ds_hash_size (tr_align X) = ds_hash_size X /\ ds_lit_bufsize (tr_align X) = ds_lit_bufsize X.
Proof.
  intros X. rewrite TrAlign6a.tr_align_eqA.
  assert (K0 : forall s v l, ds_window (send_bits s v l) = ds_window s /\ ds_prev (send_bits s v l) = ds_prev s
                 /\ ds_head (send_bits s v l) = ds_head s /\ ds_strm (send_bits s v l) = ds_strm s
                 /\ ds_w_size (send_bits s v l) = ds_w_size s /\ ds_hash_size (send_bits s v l) = ds_hash_size s
                 /\ ds_lit_bufsize (send_bits s v l) = ds_lit_bufsize s).
  { intros s v l. destruct (Z.ltb_spec (Buf_size - l) (ds_bi_valid s)) as [T|T];
      [rewrite send_bits_flush_eq by exact T | rewrite send_bits_keep_eq by lia]; repeat split; reflexivity. }
  assert (KB : forall s, ds_window (bi_flush s) = ds_window s /\ ds_prev (bi_flush s) = ds_prev s
                 /\ ds_head (bi_flush s) = ds_head s /\ ds_strm (bi_flush s) = ds_strm s
                 /\ ds_w_size (bi_flush s) = ds_w_size s /\ ds_hash_size (bi_flush s) = ds_hash_size s
                 /\ ds_lit_bufsize (bi_flush s) = ds_lit_bufsize s).
  { intros s. unfold bi_flush, put_short, put_byte. cbv zeta.
    destruct (ds_bi_valid s =? 16); [|destruct (8 <=? ds_bi_valid s)]; repeat split; reflexivity. }
  destruct (KB (send_bits (send_bits X 2 3) 0 7)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  destruct (K0 (send_bits X 2 3) 0 7) as (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  destruct (K0 X 2 3) as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  repeat split; congruence.
Qed.

(** * _tr_align from a walk whose sp is spc (DeflKitF6a.call_bits6aF's proof) *)
Hypothesis TALIGN : tr_align_run6aF.

Lemma call_taA : forall regs m1 m X (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_align X) <= PBL ->
  sp - K + FB_FRAME6a <= spc <= sp - FR ->
  getr regs 10 = zw S -> getr regs 1 = ra' -> getr regs 2 = zw spc ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_align) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (tr_align X) /\ AF m'
    /\ (forall r : reg, reg_in r TA_CLOB6a = false -> getr R r = getr regs r)
    /\ agree_out (Fbits6a S p ds spc) m m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_DflA6a_D ()) [] "#6OPp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g020cg000SS10g00;1S11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;Q!ss&8!sa%?O1S1@pB1!t6$AQ1Ag002]!sT%4=S1Bg005;S1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006LS1Df4f3f2O<g021OS1E!sY>Q1Df4O8g022cf3O1g023cg00<gS1Fg00=DS1G!sY$O1g00:SS1HQ!uk%IO2S1Jf5O2g00HgS1Kg0255g026PS1Lf6O1O1Q1J!sF$7cS1MQ!tq$I`S1Ng00ICS1O!tW+O2S1Pg027bS1QO2f5O2Q1Kf5Q!sJ&Q1DO2S1RO2!sv$EVS1S!vH$299S1Tf;g02::S1UQ15Q1H!wi$!x6$VO1S1Wg02:]S1Xg02;9S1Y!sL$WO2dO3!sv$L?S1Zp,1SO1O3Q!t%$Q1Tf<Q!sw,3O1Q1XQ!sb&!s7%!sg&f8!s[/=Q!tT0!y?&[!sc-[!s^&Q1Zf8O1O3f8Q!xTLQ1Df=f<f;O<Q1Mg008>S1\g009?S1]!tD'!s%/1!s+1!s//!s5+!s8%!tz&^O1S1_O1S1`O1!s$,S1a!s,%b!s</!s9%c!tG:1Q!sT7d!tu=!s/%a!sZ3!s^%eg00;V!v;>O6S1f!va1Q1Jf=f<O;!vL%>cS1g!w1N>f=g00@4S1hf<!{k$ANS1i!s2&BfS1j!s2&D>S1kf<O1O?Q1M!x~$Bg00F0S1lf<O1Q1l!|X&O3!sG/GJS1m!sG%m!sG-SQ1BQ1G!s?%!}:'O3O2!{i%2;\S1nQ1>!s%$nQ1A!s%$Mg02<6S1oQ1]p,3RNGg02=>S!uV$fxfB!z[$<!wF-1!y71!s//!w^5!|a$qO1S1r!wh7!wt1sQ1XO3S1tf@g02>?S1uO5Q!tX'1f>f0Q1uO5O4!v,$!{gOAf0Q1Lf?O1!{l$Q!#5;C0O8S1v!sQ$6Q15O1S1wQ1Sg01F2S1xg02?Rf0g02@Y!v|$B4O3S1y!~4,3f1O2S1zQ1TfDf1O2O3!#7a$i201rpB1120g00``S1{g02BTS1|!tb-dsf=O4f@f0!x1'O2i212m'pB0121O2i221R!s3$2O2f0Q1\Q1]Q1cQ1dQ1eQ!{=7?f>!{=$Q!{8PAf@Q1hf?O1Q1i!s,%j!s,%k!vo$!z|,Q1l!s?%!zw6Q1m!sB%!zr7?!zr7!twTBfAQ1hf@!tw%!s,$j!s,%kf@!tw4@!tw>@!tw;@!tw5Q!|d7Q!|_-!{$+FQ1tfDQ!{<2B!{<]E!{<%C!{<+!zo%wQ!zG,!z>$H!z>/!z9%Q1{Q!z/3AO4fD!z//!z%'!y|/!wWODfCQ1hfB!wW%!s,$j!s,%kfB!wW4C!wW>C!wW;C!wW7!s{-D!s{>D!s{;D!s{3!xRMJQ1tfH!xR3F!xR]I!xR%G!xRCL!xRIEO4fH!xRC!v['F!v[>G!v[;G!v[5!s]-H!s];H!s]1!w8MNQ1tfL!w83J!w8]M!w8%K!w8CP!w8IIO4fL!w8ImfJ!v=;K!v=1g02CkS1}!#8ACMfLf=!#D$%2E0S1~!sY/fM!sR'fLO8!sK%F;S20Q1]!sB%fL!v`$g02GES21fLO1!s5%H\S22!sM'p!sM&!uv$!tT&fM!yH$g00c9S23!su%g02IeS24O3S25Q1MQ23fMg00mIS26p,1pO1Q1JO3S27!#LF$d=S28!u}$@!s}&0O1g00dVS29Q1?O1S2:O3O1S2;Q!sP'fOf1O1Q!s?'<!#<g&31x!wn$!wQ+O!#9_+!v61N!v6+M!v6$Q!v1%!s=$fM!ub%21fM!v+$Q!v#%N!sV&!v#4N!|I%23!sf%Q24!s7,Q!um0Q1=Q!u>/P!u>-!y~-!u60!|8MSQ1tfQ!|83O!|8]R!|8%P!|8CU!|8INO4fQ!|8C!wn1P!wn+O!wn/Q!wn$P!wn+P!wn/Q!sV$P!wn5Q!w]+Q!wn+S2=!s:'!wq1S2>!wt3S!z40?!ww=!tu'R!tu$Q!tu+Q!tu/R!tu$Q!tu5R!tu+R!ye3R!yeAT!yeD!ycMWQ1tfU!yc3S!yc]V!yc%T!ycCY!ycIRO4fU!ycB!wL%T!wL$S!wL+T!wL/U!wL$T!wL5U!w;+U!yC-@!s:'!yC3A!wR3W!yC0B!wU;!t`$U!t`/V!t`$U!t`5V!t`+V!y-3V!y-AX!y-B!y+M[Q1tfY!y+3W!y+]Z!y+%X!y+C]!y+IVO4fY!y+C1fW!w7/Y!w7$X!w75Y!v~+Y!w73Y!xn3C!w:3[!xn0D!w=9!tQ'Z!tQ$Y!tQ5Z!t@+Z!tQ3Z!xbA\!xb@!x`M_Q1tf]!x`3[!x`]^!x`%\!x`Ca!x`IZO4f]!x`C!w'$\!w'$[!w'5]!vr+]!w'3]!w'A_!w'B!t61^!s}+^!t63^!t6A`!t6>!x9McQ1tfa!x93_!x9]b!x9%`!x9Ce!x9I^O4fa!#>^B!vn-`!v]+a!vn3a!vnAc!vn@!sh$b!sy3b!syAd!sy<!wgMgQ1tfe!wg3c!wg]f!wg%d!wgCi!wgIbO4fe!|zC3fd!vY3e!vYAg!vY>!sf$f!sfAh!sf:!w?MkQ1tfi!w?3g!w?]j!w?%h!w?Cm!w?IfO4fi!w?Eh!vFAk!vF:fV!#[=PkfjQ1hfiO1Q1i!s,%j!s,%kfi!#[=%g00P3S2EQ1]fkg00Q6S2F!tj'!#p;$g00R>S2Gg00R]S2H!s8$S<S2IQ1BQ1hfjO1O2g00TNS2J!s:/O7!y/$!t'+U`S2K!t''[Q2G!s%$HO1O1S2LQ!sw&i!sc%Q!sr&i!sr9VfS2M!sr-!se+j!se1j!se-g00WlS2N!sj'Y7S2O!sj%!va&1SQ1k!sX$6!sV%Z=S2P!sV$!sH$!sD'4!sD%[FS2Q!sA23!sA%\bS2R!wsNlfk!sh'<g00^7S2S!sL$!vl&!v#&!uG&!sQ'5!z#'!#9XPpQ1tfn!|V3l!|V]o!|V%m!|VCr!|VIkO4fn!|VC!xy$mQ!zm3!yj'!x~'hfl!x~/!s5&!ye/nQ!zT0!zG-m!zG1m!s`6!zB:!s`0j!s`0N!s`&!z87m!z8&Q!z3%n!yp+m!z3&Q2Q!s<2!#7c$!z%Oofn!sc'<Q!y|-m!y|%!s,$!u%$!sL'!y|2!ut'o!vV<n!vV1n!vV3o!vV<!s`0j!s`0N!s`&!vV7n!vV1o!v@+n!vV-!s<1!vVUpfo!sc'!vV0n!vV%!s,$!u%$!sL'5!}RWtQ1tfr!}R3p!}R]s!}R%q!}RCv!}RIoO4fr!}RHq!y6<p!y61p!y63r!y6<q!y61q!y63r!y69q!y61r!xx+q!y6-!s<1!y6Usfr!sc'!y60q!y6%!s,$!u%$!sL'5!|d7s!ur<r!ur1r!ur3s!ur9r!ur1s!u\+r!ur-!s<1!urUtfs!sc'!ur0r!ur%!s,$!u%$!sL'5!|$UxQ1tfv!|$3t!|$]w!|$%u!|$Cz!|$IsO4fv!|$Hu!xR<t!xR1t!xR3v!xR9u!xR1v!x<+u!xR-!s<1!xRUwfv!sc'!xR0u!xR%!s,$j!s,%!sL%5!{D0!u6$w!u69v!u61w!tx+v!u6-!s<1!u6Uxfw!sc'!u60v!u6%!s,$j!s,%!sL%5!z`S|Q1tfz!z`3x!z`]{!z`%y!z`C~f1O2S2T!zcEwO4fz!zcC!wq$y!wq9x!wq1z!w[+y!wq-!s<1!wqU{fz!sc'!wq0y!wq%!s,$j!s,%!sL%5!z#-!tf${!tP+z!tf-!s<1!tfU|f{!sc'!tf0z!tf%!s,$j!s,%!sL%5!yWPp+01AQ1tf~!yZ3|!yZ\p+01@!y]%}!y]Bp+01C!#5BH{O4f~!y]C!wO$}!w9+|!wO-~!s<+}!wOW!uK%~!sf'!wR0}!wR%!s,$j!s,%!sL%5!y8+Q!sf$!tQ+~!tQ[A!sn$!si'!tT0~!tT%!s,$j!s,%!sL%5!x~REQ1t!w_$!y%2!tN$!y+`D!y+$p+01B!y/FG!y/H!v/$O4!y`%!y5B!wL$B!wL'!uF$!wO[D!v@&k!uD,!wR,!s:&Q1i!s0+j!s0+!sX+5!y2&!tHRE!tM$!sn&C!tH6C!tH+C!tH+C!tH+CO1O5!x~PI!x~&G!x~6E!x~`H!x~+F!x~FK!x~LD!x~%G!x~C!w@RG!tx$!vf&E!u$&g00_IS2U!sG$O1Q1M!s{&!s6+Q1{g00agS2V!t2A!t$&FO1O8!v=$!sj%!#d[%!wI&Pp,1K!#`Q3p+01I!#n2@!y;1G!y;+G!y;+G!y;+G!y;TM!y;&K!y;6I!y;`L!y;+J!y;FO!y;LH!y;%K!y;?!sm%f0Q!xN%I!xN2J!xN'Q!xIJI!xI'K!se%!xI-J!xI?L!#sUB!tb,K!tbSJ!tb'!w&$K!tb/K!tb?M!#p9>!z'1K!z'+K!z'+K!z'+K!z'TQ!z'&O!z'6M!z'`P!z'+N!z'FS!z'LL!z'%O!z'G!x:,M!x:SM!x:'O!u9%!x:-N!x:?P!#uMA!tPMN!tP'P!tU$!tP/O!tP?Q!#rI<!yb1O!yb+O!yb+O!yb+O!ybTU!yb&S!yb6Q!yb`T!yb+R!ybFW!ybLP!yb%S!#4gG!x$MP!x$'R!uq$!x$/R!x$?T!#wKA!v{&!sg=U!#wL:!xg1S!xg+S!xg+S!xg+S!xgTY!xg&W!xg6U!xg`X!xg+V!xgF[!xgLT!xg%W!#:PH!w?$U!w??X!w?IV!w?+V!w?+V!w?+VO1O5f0!sZ2W!sZ+W!sZ+W!sZ+W!ws%!$OD&!#pF&!tb$O1O2Q1FQ1[!$PP,2S2W!zO%!sX0i!sX-!$P|6!#]{&!sM-m!sM2g00e8S2Xg00fFS2Y!tp&XO!v9$!s5$!sW&1S2Z!t'/1Ng00J=S2[g00J]S2\!$e<$g_S2]!sm/O2O1S2^g00i:S2_!sA/S2`O2Q1NQ2[Q!sf$Q!sa%!tA'O2S2aO1S2bQ!s_%!tZ,cO2S2d!t_&Kg00jWS2eQ!sw%KQ2bQ2^!y;'O!#UiR^!|&&\!|&6Z!|&`]!|&+[!|&F`!|&LY!|&%\!$2DB!z/4Z!#d-$!yu<[!yuI[!yu9Q2XQ!yk+[!yk%!y\2!xj3!sO'!yM%fQ!yH+!s<$S2gO2Q!xg,Q2eQ!s9$!xb&f!xb1!uH7\!uHI\!uHF\!uHK\!uH,h!uH,!s<$S2i!uH5i!uH,h!{&Zb!{&&`!{&6^!{&`a!{&+_!{&Fd!{&L]!{&%`!{&O!x@$^!x@I_!x@F_!x@K_!x@,j!x@,!s<$S2k!x@5k!x@,j!z`>!tw$`!twF`!twK`!tw,l!tw,!s<$S2m!tw5m!tw,l!z7Xf!z7&d!z76b!z7`e!z7+c!z7Fh!z7La!z7%d!z7O!wo$b!woFc!woKc!wo,n!wo,!s<$S2o!wo5o!wo,n!yf2!tN/d!tNKd!tN,p!tN,!s<$S2q!tN5q!tN,p!y=Vj!y=&h!y=6f!y=`i!y=+g!y=Fl!y=Le!y=%h!y=E!wF/f!wFKg!wF,r!wF,!s<$S2s!wF5s!wF,r!#3T2!t/8h!t/,t!t/,!s<$S2u!t/5u!t/,t!xMTn!xM&l!xM6j!xM`m!xM+k!xME20!xMLi!xM%l!~dH!w#8j!w#'!v|,!s9&!vy3!sE'k!sE&!w,&!sx4!sF&!s&$2!sf6l!sfBl!sf,!x+O22!x+%20!x+6n!x+_21!x++o!x+F4!x+Lm!x+$20!x+C!v^1n!v^Bo!v^,g00k5!ubC5flushp,2ra!uo0,2HH!uc&MQ1Kp,1K!sF$!tI$!s0$g00lPS2vQ1[Q1H!%8E0!%8?'2w!t^$1S2xO1S2yO2S2zO2S2{O2S2|!t-+Q2ep,1SO2S2}Q1KQ1!$pN$!%7r2!%9f1qO1S2~O1S30!t5%!s$,S31O2S32Q!t=$33O2S3!xm%Mg00lmS35!vv$!$Ca%!vp%1N!$Cr+2WO2S36!sf$O2S37!tz/!$9m'!s^,K!s^08!s^+9!s^1M!s^3!$1\'!#SH$!#=0'2S3:O2S3;!sp+<!sp16!sp3!$OW,2S3=!up&>O2S3?!sa1O!sa3!s7&!w63!x+'!vo%@O2S3A!t]+B!sz/g00nVS3C!yq$!t$-!s8+Q2dO2S3D!se+E!sb/o\S3F!sb,35!sb$!s8'!#@P%2ZO2S3GO2S3H!sm+IO2S3!ug$KO2S3LO2S3MO2S3NO2S3OO2S3P!#47$2|Q3P!#3ZO7!#3Z%5!#3Z423!#3Z_6!#3Z&24!#3ZE9!#3ZJ22!#3Z$5!#vFB!v%%MQ34Q3O!v2P;!v2&9!v267!v2`:!v2+8!v2F=!v2L6!v2%9!v2B!v%&MQ37Q3N!v2P?!v2&=!v26;!v2`>!v2+<!v2FA!v2L:!v2%=!v2C!v%%MQ39Q3M!v2PC!v2&A!v26?!v2`B!v2+@!v2FE!v2L>!v2%A!v2C!v%%MQ3<Q3L!v2PG!v2&E!v26C!v2`F!v2+D!v2FI!v2LB!v2%E!v2C!v%%MQ3?Q3K!v2PK!v2&I!v26G!v2`J!v2+H!v2FM!v2LF!v2%I!v2C!v%%MQ3BQ3J!v2PO!v2&M!v26K!v2`N!v2+L!v2FQ!v2LJ!v2%M!v2C!v%%MQ3EQ3I!v2PS!v2&Q!v26O!v2`R!v2+P!v2FU!v2LN!v2%!%4UB!v%$g02Jmp!#Hy\A!u-$g02LIS3Q!#sI&2S3R!w4$Qp,1Sg01j\S3SO2S3T!s=%!#Fl2U!s='!#FK0V!s='!#F&&!#Ep$W!s='!#EO0X!s='!#E'%g01XYS3YO2S3ZQ3Q!#DB3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3a!#CD$3RQ3a!yHPX!yH&V!yH6T!yH`W!yH+U!yHFZ!yHLS!yH%V!yHC!v%%MQ3TQ3`!v2P\!v2&Z!v26X!v2`[!v2+Y!v2F^!v2LW!v2%Z!v2C!v%%MQ3UQ3_!v2P`!v2&^!v26\!v2`_!v2+]!v2Fb!v2L[!v2%^!v2C!v%%MQ3VQ3^!v2Pd!v2&b!v26`!v2`c!v2+a!v2Ff!v2L_!v2%b!v2C!v%%MQ3WQ3]!v2Ph!v2&f!v26d!v2`g!v2+e!v2Fj!v2Lc!v2%f!v2C!v%%MQ3XQ3\!v2Pl!v2&j!v26h!v2`k!v2+i!v2Fn!v2Lg!v2%j!v2C!v%%MQ3ZQ3[!v2O30!v2&n!v26l!v2`o!v2+m!v2E32!v2Lk!v2%!${UB!v%$g02MZ!#@8]!#b3&KQ2eQ1D!#[o%D!#@>&bO2g02Nn!#ABcQ1Kg02PDS3cQ1PO2S3d!#c?&Q!#c:-!#au$eO1S3fO2S3gO2S3h!tT$QW!t;&3HWF!#iC'!%wW'!%YY'!#]F$!s5'!t+-9O1S3iO2S3jO2S3kO2!x&$!%miC!x+$!%Y[&RfS3lp+03!tC$Mg02T=S3mQ1]!s;$p,1SQ3!%KY%!s=,!#C`/!sB4K!sB>!#Cj,!sB4!#Co,!sB4!#ay&3!%ER&B!s%$K!#Cu+f1O2S3n!#aP$f!z]$S3oQ3DO2S3pQ35Q2ef2O2S3qg02UJS3r!t,&8f4f3O4!{1%S3s!{:+000i244len'!{H$4i252P!s2%5!vL%VVS3t!tu+1RQ1O!w,&O2S3u!t{$g02WfS3v!w,,!u5-F!u50w!s:$oQ3HO2S3xQ!t[1!tS%!tM/YBS3y!wY53!v]$y!vv5!s?0!#GP/3!v@%Q!#d0$z!sK&4!#dU,3G!~M'!}|'!s$5!#4yO8!#4y$36!#4y434!#4y^37!#4y&35!#4yE:!#4yJ33O4!u#$!#4yBl!tI&!{+06!|[96!|[>6!|[>6!|[>6!|[>6!|[;3nQ3pQ3qQ!|#+;!|#1{!zJ>Q!{l+6Q1RQ!{`&Q!{[%6!{[/3wQ3xQ!ssBy!v853!s?0!{:96!{:4!{/'7!{/T!vQ-7!x$97!x$>7!x$>7!x$>7!x$>7!x$M<!x$1|!x$H7!x$57!x$6|!x$E7!x$;7!x$;7!x$<8!x$P!#4/O<!#4/%:!#4/58!#4/_;!#4/'9!#4/E>!#4/K7!#4/$:!#4/B!yI'9!zx9:!zx>:!zx>:!zx>:!zx>:!zxM?!zx1}!zxH:!zx5:!zx6}!zxE:!zx;:!zx;:!zx<;!zxR!vO-;!wg>;!wg>;!wg>;!wg>;!wgM@!wg1~!wgH;!wg5;!wg6~!wgE;!wg;;!wg;;!wg<<!wgN!#3_O@!#3_%>!#3_5<!#3__?!#3_'=!#3_EB!#3_K;!#3_$>!#3_J=!z_>>!z_>>!z_>>!z_>>!z_MC!z_040!z_H>!z_5>!z_5!ssBy!tx&!z_9>!z_;>!z_<?!z_P!vM-?!wI>?!wI>?!wI>?!wIMD!wI11!wIH?!wI5?!wI61!wIE?!wI;?!wI;?!wI<@!wIL!#3$OD!#3$%B!#3$5@!#3$_C!#3$'A!#3$EF!#3$K?!#3$$B!#3$JA!zA>B!zA>B!zA>B!zAMG!zA12!zAHB!zA5B!zA62!zAEB!zA;B!zA;B!zA<C!zAN!vK-C!w'>C!w'>C!w'MH!w'13!w'HC!w'5C!w'63!w'EC!w';C!w';C!w'<D!w'J!~DPH!~D&F!~D6D!~D`G!~D+E!~DFJ!~DLC!~D%F!~DKE!y{>F!y{>F!y{MK!y{14!y{HF!y{5F!y{64!y{EF!y{;F!y{;F!y{<G!y{L!vI-G!ve>G!veML!ve15!veHG!ve5G!ve65!veEG!ve;G!ve;G!ve<H!veH!}`PL!}`&J!}`6H!}``K!}`+I!}`FN!}`LG!}`%J!}`KI!y]>J!y]MO!y]16!y]HJ!y]5J!y]66!y]EJ!y];J!y];J!y]<K!y]J!vG-K!vGMP!vG17!vGHK!vG5K!vG67!vGEK!vG;K!vG;K!vG<L!vGF!||PP!||&N!||6L!||`O!||+M!||FR!||LK!||%N!||KM!y?MS!y?18!y?HN!y?5N!y?68!y?EN!y?;N!y?;N!y?<O!y?H!v%=T!v%19!v%HO!v%5O!v%69!v%EO!v%;O!v%;O!v%<P!v%D!|@PT!|@&R!|@6P!|@`S!|@+Q!|@FV!|@LO!|@%R!|@B!xy;V!xy/!xvHR!xv5R!xv5!t2/W!t2L!xA$R!y5;R!y5;R!y5<S!y5F!uR-S!uR5S!uRAX!uRQS!uR;S!uR;S!uR<T!uRB!{_P!$GN%3!$GN53!$GN_3!$GN'3!$GNE3!$GNK3!$GN$3!$GNC!xJ'U!xJ5V!xJA[!xJQV!xJ;V!xJ;V!xJ<W!xJBg02ZVg02[1!|r'O2S4:!$-+$\C!s;,!s8%]Q!s8'g02^Vg017ZS4;g02_lS4<g02a0g02b4Q1<g02bZO2O1g01;PS4=Q4<O1O3!vW$g02cg!t%%1g02e@!s2&!td%fQO3Q4:g02fX!y/>!z<%p,2HF!$56&h0S4>!zT'!''A4!s%2;!$rD14?!s1,@Q1O!siF!s%+!'-+12Q1_O1S4A!t11!s$;Q4@O2O3S4BQ1MQ!u9,!%HL%S4C!s>/!#xt&3S4D!sV0!yO0S4E!sC1K!sC0F!sC1!#Um,3S4G!sC1!z5/S4H!sC1!#Ao,3S4I!sC0!zV1S4J!wm%i2S4K!uB4L!sa$K!uB9M!sC1!uB1N!sC1!uB1O!sC1!uB1P!sC1!uB/!s@0!|o21MQ3z!u]-!|s6!sG$K!sG>!{R%S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4!}G$XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^!#9t$4BQ4!$NWO3!%Hv%3!%Hv53!%Hv_3!%Hv'3!%HvE3!%HvK3!%Hv$3!%HvB!v%&MQ4CQ4!$NWO3!%C~%3!%C~53!%C~_3!%C~'3!%C~E3!%C~K3!%C~$3!%C~B!v%&MQ4DQ4!$NWO3!%?y%3!%?y53!%?y_3!%?y'3!%?yE3!%?yK3!%?y$3!%?yB!v%&MQ4EQ4!$NWP!%<n%3!%<n53!%<n_3!%<n'3!%<nE3!%<nK3!%<n$3!%<nB!v%&MQ4FQ4Z!v2P!%:S%3!%:S53!%:S_3!%:S'3!%:SE4!%:SK3!%:S$3!%:SB!v%&MQ4GQ4Y!v2O4!%8Y%40!v26!%8Y_4!%8Y'3!%8YE4!%8YK3!%8Y$4!%8YB!v%&MQ4HQ4X!v2P6!v2&4!v2542!v2`5!v2'43!v2F8!v2K41!v2%4!v2C!v%%MQ4IQ4W!v2P:!v2&8!v266!v2`9!v2+7!v2F<!v2L5!v2%8!v2C!v%%MQ4JQ4V!v2P>!v2&<!v26:!v2`=!v2+;!v2F@!v2L9!v2%<!v2C!v%%MQ4LQ4U!v2PB!v2&@!v26>!v2`A!v2+?!v2FD!v2L=!v2%@!v2C!v%%MQ4MQ4T!v2PF!v2&D!v26B!v2`E!v2+C!v2FH!v2LA!v2%!'F4B!v%&MQ4NQ4S!v2PJ!v2&H!v26F!v2`I!v2+G!v2FL!v2LE!v2%!'ClB!v%&MQ4OQ4R!v2PN!v2&L!v26J!v2`M!v2+K!v2FP!v2LI!v2%!'BfB!v%&MQ4PQ4Q!v2PR!v2&P!v26N!v2`Q!v2+O!v2FT!v2LM!v2%P!v2CPQ4Qg01H`S4_!u0C!$mz>Q2H!&k&&g01J7S4`g01JbS4a!sA-!$l#$2e!'da+S4bg01K:S4cg01K_S4dQ1BQ4aQ2[Q35g01L>S4e!sj$eg0169S4fQ1BQ2eO2S4g!&lG'!$m;&!sD%!t--hO<g013lS4i!%T$14PO1!sJ%jO1S4k!%N&&[Q4j!s>%lQ4iQ2aO1S4m!sD'bO2S4ng014QS4oQ1[Q2yO2S4!$jm%Q1[O2S4q!sU'y!uj+2zO!$;k%S4r!s/'s!$qN&!s\$tg0159S4ug015US4v!t,%f1O3pB0000i262Ha!x/$6S4wQ4tQ4u!t9'!t-+!y0$6S4xQ!to%3fO2S4yQ!td+3f!td+3g!td,z!s/'{!t#&!tO%3f!tO,!tI'|!tI0!sk,!tI'}!tI'iO2S4~!tI-i!tI,j!tI+50!s/'1!tI1i!tI452!tI1j!tI253f1Q4fg016Sg0179!v}'O2Q4qeS54O1S55Q50f4Q!s3%6Q4zf7!s3&7Q4rQ4=g018:S58O1g004[S59Q!s3%1L`S5:Q1B!s3$<lS5;!s3'@8S5<g01=nS5=!s;'>YS5>g01?8S5?Q5?g01?XS5@g01@\S5AQ1Bg01AGS5B!{>+5Cg01AjS5DQ!s<%!{6,5EO4g01C4S5FO7g01D^Q!t;&Q5@O2S5Gg01E@f0f2!{s$xg01FRS5HO2Q1S!s6%G2f0f2O2Q5HO3dg01G^!tJ%f1O3O4S5Ii274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q4bf0i2:7__arith!s<$:i2;7__sat16!s7$;i2<!s7&4!s7$<i2=!s7&2!s7$=i2>!s7&1!s7$>!s='?!s=&3!s7$?!se'@!s=&5!s7$@!t5'A5cstr0!s5$Ai2B4cstr!s4$BO4Q4`Q4a!&xa+G!s%7LO1S5JO1S5KO1S5!s5$MO1S5NO1S5OO1S5P!$y~%!$z=&!%_8$7O1S5QO1S5RO2S5SQ4cQ!#5'0Q4e!#4e4hQ5PQ5R!#4n%!sb%TO<Q4kQ4lQ4mQ4nQ4pQ4sQ4wQ4xQ4yQ4{Q4|Q4}Q4~Q51Q52Q53Q!{@$Q!{9$Q!{2'!zx$Q!{$&Q!z{&Q!zv&Q5<!yW,>Q!zb$Q5@Q!zX$Q5EQ!zC+!tc%UO4Q5FO7Q5GQ5I!y6%!y&%!xy&5Sf!w?%:!wT%!wq%!x6%!xB/!x7/!x+/!w{%!ws'O@g01M>S5Vg01NES5Wg01Na!#sN$O2S5XQ2Hg01OAp,1K!#:U$!#::$!#:Z,O6S5Yg01PTS5Z!#t1%2eQ2eO4S5[O4S5\Q5WQ5X!w^+5YQ!s?%]O2Q!#;ad5L!z3'HQ5L!#;M/4O1S5^O2S5_!yA:HQ2eQ4gQ5LQ5^!y7'!sX$`O<Q!#:u4Q!#:u%5aO1S5b!#:u+5a!s>%c!yf~!yfCC!yf-!u:$d!yfD_!yfo!wN&5LQ5PO2S5eQ35Q5^!{C&f!wI9!w@%5`!}Z&5TO<S5gQ5bQ!vj~!vjEd!vj$!}GEf!v_gS5h!vb'O@Q5VQ!|B+5L!|=,iO2g02jM!|?_O<g02kaS5jQ1f!sc'!$C#'1MQ!%n//24O2S5k!%h,&5lQ1MQ3!'9}$1U\S5mQ1KQ5k!#u''O2Q1KQ3=p,1S!sY%n!#vo$lcS5oQ1f!%o14VO1S5pO1O1S5qO2S5r!sC$8O1S5s!#u@$!s`:2!#{8,2Q!%o[+S5t!s1,uO2S5vQ1[!sq@1Q!sZ/wO2S5xQ1IO3!sW&!#w[/!#Ih$S5yO2S5zO2S5{Q5j!#JH6RO4S5|!w,0f0Q5lQ5{!vh&5z!sa:VO4S5}!sa3!sX%1MQ5nQ5y!sa:ZO4S5~!tD4nQ5yg0127S6!tR$!x9'Q!wj$Q5oQ4;!z1$!#7l%p!$wq&S61!sA2!$IQ0S62!sF31Op+04]Q1QO2Q1QO4!}D$XO1S63O3S64O3S65O3S66Q5rQ!xW-66Q!wu166Q!wR-66!wR867O2S68O2f9Q6!vE$68f5Q6!um$67f1!s1$!uX91O4S69Q!t]%:!t]3:!t]'S6;!s:-!t`%S6<!s7&!#}l06=O2S6>O2g01elS6?!t8&Q65!t-%!#9P5!&9G%S6@O1S6A!#9P+6@!s>%B!#5d_1B!#5g2g01<NS6CQ1Bf!t/$D!#5qGg01BQS6E!va$3O2S6Fg01D7S6Gg01H=S6HQ1BQ6F!#:$&qO2O3S6I!#6IAi2C4__x1pB012C!t+$Kf0Q1Nf0!sj$S6JO2pB112Cf0p,1SO1!#6wd!#6t$Q6AQ!v}tQ!vnJQ!vN&I!vN'sO2S6KO3Q6GQ!vj23!wn$LO3S6M!vmB!ve/Q1NQ6J!t$$!vn%!sn%N!vn{O7Q60Q6;Q6>Q!{b1vQ1[!w4~!w4GF!vv65u!zb%O!vsN!zZ+uO2S6P!zZ~!zZ~!zZJO!#S1&[O2S6Q!zZ&!zATP!sg$Q!z7~!z7%<Q6=!z72xQ1I!z7~!z7\w!z7%R!z7WwO2S6S!z7~!z7~!z7JR!z7'IO2S6T!z7[S!sg$!z7~O7g02mlS6UQ69Q65!#>N-Q6!$~E/Q64!s51!zS~!zSKF!z=Pf0!ve,!#Ip+!z7~!z7W!#@~80S6V!un$CQ1Bf2O2S6Wf!#P%'O4S6X!z^PFg01SKS6Y!s4$!#AJ$!+PY%2S6ZQ6TO3S6[O3S6\!w0$\!w0Hi2D4__x!#md$D!uE&!{2$f0Q1Ff1!{w&]O2S6^Q6^!wW'!s+$Df0!%Yw-!#NY'!wgkO7O5O4O4O4Q67e!s0&!#KQ8]O4!#KN/ei2E2_H!uN$Ei2F3Ap3!s3$Ff1f0O2n20110!s#$12!s/&i2G1!sX%Gi2H3Ap!v5%H!sX=!sS'I3Ap!#D~$I!sS?212G!u6:P!u62Q60Q1MQ1KQ3i!#[U$2Q1K!s0$!#S'%!#Ma/!#MO'!#M8:Q!#l3$6_Q3iO4Q!#M3$`O3S6aO3Q!s=%3S6bQ!&sQ&4T!s<,c!t:$m!t\$2Q6_!tZ,p!#T,&6d!sG'=!sG0!y+-O2S6eO2S6fO2S6gO2!#Kb5S!#Kb&hO1S6i!#Kb,h!s>%j!}e_p-0!s%%!v9'!}t%;Q58g018fS6kg019RS6l!#KF$:;S6mQ1BQ5JO2S6nQ!s?$Q!s:%2LO2S6o!s4'HO2S6pO3S6qO3g01:dS6rO!wU%8Q6k!sb05!sb$s!s:1KO2S6t!t21!#vq&S6uQ!t+%vO3O3Q!t%%!#3~$!s7$!#77'!#3}$!s+%Wf4!#40%4O2S6wO4f!sH+!s=$3O2S6xf4!#4G+O4Q!#or+=JS6y!#4K6g01RCS6z!sB;gS6{!sB7f6O6S6|!#5IA!#55$7O2S6}Q6Gg01SnS6~!sB$QQ10Q3eO1O3S70!#5;%S71O7Q29Q5?O1Q!u%9Q!t|9!#cpC6G!t_'^O2S72!tA+3Q!uZ:7O6S74!t_y!tY&4O2S75!tj$}!#87&!t\:8O6S76!t\zH!|6%CTS77!s7$}Q75O3S78!#PW&iO2S79!#B-%!#>=&S7:!#>mF!sz,2O3!sa+;!uB/!u'V79!#?q1!#@FE!z:-2x!$`&%5FO7O7O8!s$%!#<V@!#<N$i2J4__x!#:#$Ji2K4__x4!s4$Ki2L4__!#9<%Li2M4__!#9w%Mi2N4__!#:_%N!#4t81Mf4Q1Kf1Q3gO2S7<O!&Ze+f4O2f6!s7'f4!~U$7=f8!sJ+1NQ1Of4f5O2!wy$f3O2Q1Kf3!s=%6!#^<%7>!#:3'f4!sH%4!#:,%!#}U'!s+5!#>m'!s+$J!s+$K!s+$L!s+$M!s+$Nf0Q2{Q3bQ3dQ!%tH$!#g{$+04]p+01`p+01ap+02\p+04WO;!#?NjQ60Q6bQ6gQ6UQ61Q6a!#;B$!s5$2Q6`!s5'?!s/'!#;y%Q6iQ!#:1`Q!#Gz]!|,&FQ79O3S7?!|A$?!#KyOOf0!}Y&@Q7@!#K{,+04]!#H8n!vF~!vFD!#Gi$7?!vF&A!vF$A!#OAQ7@!vG&BQ7B!vG|O7O5O5!zN$cQ6fQ1=!}W'Op+04R!tR&Cg01aNS7DQ1<f0O2S7E!#z,$7E!tz$C!sN$!}M$+031f1!#BI5U!#BI%7FO1!#BF+7FO1O2!#BCa!#4G0B!#A93!#@r'nQ6vO3S7GO3S7HQ!#Af7sQ6q!#A#5S7I!#A&7!#@W%f2Q6wO4S7J!#A$'!s@'3!#A2%5O2S7K!#A$-!#;an!}S%72!z3&L!#?-,!&e<%2S7M!#9zG7MQ5D!{+'L!sw$!#9u'!#A'~Q1BQ2wO2S7N!#<k'OQ74O7S7P!#?5{!#5,+6ZO3S7Q!v`&R!}m$2!vPI2!#>},FQ7N!vP8!xDWQ!t#$!w~'S7S!x%NQ!uH$!tW+S7T!#>yL!#>q$!#>i&O4__x5!s4$O!#>o$S7U!}/6!#3B&f3!#3?%Vf2O2Q35f2Q1NQ7V!s=&W!#=t$X!#>p+5!#>p$S7Y!#>`/2!#>y$Z!s^&[!,&t-f2!#>f+\!tI-f4O2S7]!#?B$5f5!tH$]!s<%^!sU%_!#>vQO!#>|$S7`f0Q3b!$Gm%_Q!#5g$=O2!#>|'f<p+01cp+04YO9!#7Mk2i2P2Hx!wB$P!s+$3Q6ceQ60Q6dQ6e!#;7R!#63Es!#63,u!#Oj,!sM;tQ6qO3S7a!#6;7b!#6;1!#5~,6xf5Q!#5oGg01U8S7c!~Ha75Q72O3S7d!s-$!#JG1e!soBM!}G$d!#5gK!#4h~7d!#4Z%f!u;$Z!#K$HZ!#4Z+75Q7NO3S7g!uF5!w,XM!#5^,Z!#90-!tbG!wL+!#LT&!#4WR!#4O-!{H6!#[w$1NQ7Zf3O2f0!$1K$6NQ7ZO2O2Q7YQ7>!sM+f3Q31O2Q1Of4!#4-%hO2Q7=!#KC9!#3EC!#3B'!#K1-Zp,1Sf;p+01^p+04T!#3</!#Fr}!#7e6BQ!}_4!#@t27K!#Zs-w!#@l'6O2S7i!#@lF!yo:!}0D\!}0R!|f:7OQ!#WEz!}>%!#BDL6GQ!}0l\!~4-M!~u&j!tWN!}3ji2Q4__x6!s4$Q!}A<!}D+7^!}=+^Q7]!#h7&!#>S$6O2f7!#V215f6!#V2&!#Uh'!s=$7!#>J$!}u/1Ff4Q1I!s{%Of5!#Kl%Q1Kf5f3!#VD;!~#CQ!~,?!#n_5f:!~<-:!~<Y!#nK$O4g02o;!#l?6Q!$_b$Tp,1!%DX/!#j4$1QO7S7keQ7kp,6TALIGN!$bP%5|p+04U!s'%!#m%+!ss%+04Sp+04Wp+04R!$bZ$Og030U!+~f1Q5|!$BV0!si&U!sn+EO=p+04Np+04Mg031e!$C5`fmp+01Lf{p+01lp+01\!#Q+5T!#Q+&lO1S7m!#Q/,l!s>%n!#Q2e!#AJ0g01V6S7o!s1&_!{V$IO2S7pQ6uO3Q6p!#AY3!#Vb6!#MxnE!~A0!#f9:3O6S7q!#48,!s{ACQ5DQ!#xp%FQ6T!#K2+!#3CF!~u+!&S5-f0O2f!$f0+6]!$_N/C!}/,k!|v,p+01`O3!|f-!#H:_S7rf0Q7mQ!y1d!#5N/!#G^2o!#W1%s!xx2S7t!#pj:3!#}e,7u!#Gf-!s@0vO!#V_w!$aJ+2!s%O1!s%Q!%Hw+!s$[S7wO2S7xQ6GQ78!{XB5O6S7y!#?2\:Q6|!|>K!#I&%xQ!#n]3!#<]UL!s+$M!#k_3!|[$7wQ1Of1f2O2S7z!#j|&!sA%[f1!,WC'Q1NQ7w!#<;$!#;S4!#;M6!#j_%f0!#|^%^Q1RO2S7{Q3h!#;N/^!#j[&4XO7!}Qk!u%&3cQ1QO2p+04RO2e!}bk!}e@nQ7sO3S7|!#7_;!}b36xO4!$0P-!}JZ7yQ!#yc]73!z_$S7}!sg[4Q!#uW/!{HA!#vD$0!{=-!{?\B!#t%:Mf3Q!#st03O2S7~!{:%Mf7Q1Kf2!#Dz'Kf3!$s00!{IJ!s+$N!{O$Q1NQ1P!|5$!{A$O2S80!#s?,!{Y31b!{^%!#[Ekp+04!|}$Jp+04Ifig0339!$~p&P!#AN$!#kw%1QO2S81Q1Qf!|$i!{z-!#ov2!{S'1!{S$!#iLwR!#Mh0!#7R/!s`A!#dh$j!#?yN!zF1!#6V4!#KH$0!#@/$!#63%!#zX%Q7zQ7V!#@<5!yq0f0Q7{!yB%!#6'-XO5!yAk!tu$PQ81!#5om!u}-BQ!#@,3!#`X$!xnF!#42^!#3}F!#\d'2!#kD6!yCAAQ6G!#l}0ZQ7MO3!s'$!#=<\K!#=B?!ym$7~!#Q~$Mf6!$&,$1Of2f4!#R'%!#j#+!z/$!s'%7^!#=BGK!#=H18!#Qf6^!#4^,8!zCpNQ81!$cm%!+8q'2S82O2eO8fag034?S83!#4t$!#Ql$4!#4_k!#}Q=!#G9nC!#CM/S84Q!#MU/84!#LxHS85!#L{/2e!#Lv'!s4%1!#Lu6S86f0Q!&x%$p+02Y!#Lrl!wNe!wH4!$wWU6L!#]V'!vb9!%1I&1O2!$wTl!%5O&4O2efEO6fQQ!zd'!$QU/!vAe85Q!x1%!&VO+p+02I!x6orf5O6O!%E7PYQ1Zg035WS87!ta$4!+:i54!+:i1!,lZ1!#]74!+9[$4W!#[g,!%?,'VO1O;!%>|8!+:d5O!%>U5!uWPZQ1ZQ!uR'X!uR6V!uRRU!uR%X!uR7W!uR=\!uRG!uPP[!%Cz%Y!uK6W!%Cz_Z!uG+X!%CzE!,Lk95}!tk$!&,`B!uaH\!x3/!'E?54X!x3R!'D1$!#qG$!x33Y!x3=^!x3A!uAG]!uA/[!uA12!vP&!uAPX!uA%[!uA7Z!uA5Tf4!#9c$!uG$_!uG?!zLP_!zL&]!wd6[!zL`^!uE+\!zLFaf1O2S88!zO6~!tn$!zOC!u[B!x',!u`24!u`6!x'1!tO&!wo7\!wo76!wo$!uA3O!#pE&!tq9`!tq/!'KF15!t9$f1!yvP!'J8$4^!u,/1!u,&]!u,77!yv-!'KG5!#7fQc!yn&a!yn6_!yn`b!wD+`!ynFe!yn%9!%R;G^O4S8:!u,$!z,C!ul9b!x4/!%zc17!t0$f3!x4=!tI&!wx/4!ua-!wx4:!z#%9!wo5!y7G!'M=$4b!t=/5!t=&a!t=7;!y7-!'NL7!y5Ng!y5&e!y56c!y5`f!y5+d!y5Fi!y5%;!y5Hb!vP%!,QcB!wAE!%{g$4d!wA/7!u+&c!wA7>!xX%!tu2g0375S8<Q16f0O1Q16f1O!&:k$SQ16f2O1f1f0O!,x`&7Df3f2O2!s/%!x/$S8=!sx%!sI,!#LC$!s/$0O2!sc&6f3O1!sA$!tP&S8>Q8=!sB&4O1!t$$!sB&g037Sf2!tJ%f0n2001!$i/&!s-%0i2R2b!vS%Ri2S2b!$WK$Si2T1n!s1$TQ!uO48>!un$R!s+$S!s+$Tf0Q1<Q1tQ1ZQ1sO1S8?!%ZI&sO2!uL+!sK%!uN$Q1<Q8?O2O3dO!%P<$G!w/'!-9k$s!-A;&<!sj$dO3Q8?O3g01YaS8@Q1=Q8?!sV$!{B9j!$O%$!&$&1?!z[%;!{A&i2U1b!u_$Uf6Q1tf0O6!sw;i!|;&g!sx1>!zK%!'5g$O4g0387!#~12!z;6eO4S8A!#~H7hf;!t6&!zI$g!#HL%f3!#{n$g:S8B!$m4Jf!#X\'!$m1$O3O3f0!$+'%M!+2f$S!z%$35f1!%?|&3SO2S8CO2O2S8DQ!t=,!t4:g!t44!|8%BQ1ff!}E&!t;+!s{$E!$F%$!t2'F!$#w5!+9o%S8G!$Q}-8G!$Q}e!#\L+!#f$9!#f-&2!#nT+f2Q6D!#f:x6}!$4|P!$K?'6}Q6L!$K?-8H!$52B!#x,94O6S8I!s[;8HQ7y!$4_$!#`fK!#`Z7MQ1K!$vF$S8JQ35f0Q1Nf1Q31O!$3Z&f3!zZ+!'QI%8K!z['f2!sP+!#a/$!#7-,!#`e-!#`Y%S8Lf0!st+!&AD'f?!{U%?Q36!z=%M!sK-K!sK48!sK%N!sK-M!sK4;!sK%O!sK-6!sK4=!sK%P!sK-O!sK3!+7d-3YO2S8Q!s\%R!s\,!&B$'f?O2S8S!t,&DO2O2g01j?S8T!#;a&O!$87+1P!sV%U!sV%8!#<%$,1Sf?f<!#jxm!tv+1Pf3O2S8VQ35f3!t?&!#4%0!sF$W!sF&!~l&X!wz63!v>%3!wz+Y!wz6!sK,!wz&Z!wz6!sK,!wz&[!wz6!sK,!wz&\!wz6!sK+!wi']!wi7!uX$^!st&!wi$Q!wd1O2O2e!#6c+!#6Z+!#g1$4!#8:2!%Lq+!&IU,4S8_!sF4!',d-S8`!sF4!&zf-S8a!#84;!&fW/S8b!sF3!&IP/!#9_+!s$,S8cf3!u\&1f!s1$!~}$Pf0O1!#9VDh!#9V4!y_&8\!vW7!s[$i!s[2!wu$!tN%4!#:1+!xa,4!x<%4!xa+d!#:35m!#:3&e!#:3/e!#:3h!s%/!uB'!#:B@!$d%+7uO4f3!s=21Q7v!$d6z!$cz%VO2S8f!#:_Y8fQ!%4g/qO2S8g!$;$$!#:u-h!#:uB7y!#;7;|!sZ<4!s@<6!#<,Q9O6S8i!#<,;h!s^;:O6S8jO7!s$-!$+5_i2V4__p!$yp$Vi2W4__p!$b,$Wi2X4__p!$JO$X!z/?1MQ!#=4/1Ff2!$IT%O!#=;%4Q5mf5Q5mf6Q5mf7Q5mf8!#5T%!#=F/1Ff3!$Bs$8k!se%f9!#5O-!#=X9!$,85!s+$V!s+$W!s+$XS8l!#=v/!#7>&A!~$%A!#7>'m!#7>6AO2S8n!sO%!#7>/!#9#2!su+!#9#&o!#9n2!sH,!#9n%p!#:]2!sH,!#:]%q!#;J,!sC,!v1$S8rQ!#<-'!tt$s!uE&!wE%!$Lf5Af<!$L^/!#=Vl5O2S8tQ35f5!#=V7!$fz'!#=S&u!#=S5!sK+!ut'v!#=S5!sK,!vc&w!#=S5!sK,!wR&x!#=S5!sK,!#7p%y!y;6!u/,!y;&z!y;7!uu${!st&!#=S?8cf5!#;$+5!#;$9!#:B1j!#:B24!v~-!sJ&k!sJ$S8|!$k-/8|!s=$!t`%BQ63!ty%}!tN&6!#;$,!sm%l!sm&~!$U,$5f6!sm$~!sm,!#;44!+\j%S90!#;4-90!#NAo!s%+!$xFD!#N[-wf5!#N[,!s2-!$^t,!$xg,!sa-7K!sa;S91!$y+~!%Hn,5Q!vw%!$y<%93!#</Y93!$y+0S94!$_Vv!%;4/1!u4+5!$8|'!%:sy!$:4$9!%<I'96!sVA9!$xm095!$4O6!#>3:TQ76!$j/gB!$43:BQ7XQ7YQ7\Q5mQ7_f9O!$iXY!#;_$!#;D,p,1SfC!~8%C!#9?&97!#735!sK,!#73$98!#735!sK,!#73$99!#735!sK,!#73$9:!#735!sK,!#73$9;!#735!sK+!#73%9<!#736CO2S9=!st&!#738!$y&'59fC!$xz02=p+053!#;ny7O2S9>Q35f7!#;n77!uX%7!#;n&9?!wa6!sK+!wa'@!wa6!sK,!wa&A!wa6!sK,!wa&B!wa6!sK,!wa&C!wa6!u/,!wa&D!wa7!uu$E!st&!#;nB7!#;n+7!#;n363f6O2S9FQ8T!sK&8O2f0n!#i4&!%Sb%f0O1!#iJ,2110!s3&!sF?1!sF31!sF;!s+$3Q1B!tS$!#f?4fO4S9Gf0!#Pc'!$9103eO!#q0$!-wAD;!#fg+O;Q1{Q8A!#g,%O3!#sM8!sk6<!sk&h!sk'9Gp+04if<O3!#rrO!&hO%4!&hO54!&hO_4!&hO'4!&hOE5!&hOK4iO4S9H!u&$!#rrQ!vf6>!tq&j!vf+!t$&?O3Q!-k;2!tZ5jO4S9I!ud$!s|/@!s|&lO1f8!uq&!-cT0@!sU,!sP'!-c\-!sE$!sA-!wG$21!s8-1!s8$2!sS'p!sS31{Q!tg&f@!&#B$23!s}&!-H],@!$<h-O!,K9$!,K6+4n!}\$!,K6$!-Dk+B!,]r?!s$'!uk6A!uk2m!uk1A!uk-m!uk4m!uk1A!sn2!uk'!wk6!+AU$4nfA!un+A!v#3A!v#Ao!v#8C!v#F!}CO53!}C%51!}C6o!}C_52!}C'50!}CF5!}CLnO4S9J!u&$!}CC!xz1C!xz2o!xz1D!xz,!u$$!xz0!s8$!xz-D!sn,!sS,1{Q!tg'D!xU+D!xf3D!xf@52!xf8F!xfH!uA'E!uA-1!uA41!uA1E!uA-1!{=Ao!{=$52fE!uD+E!uU3E!uUA3!uU8G!uUD!{;P!+|t%5!+|t55!+|t_5!+|t'5!+|tE5!+|tK52O4S9K!u&$!{;B!xP%G!xP-3!xP44!xP1H!xP-4!zk/!t?&H!x'+H!x<3H!x<A6!x<8J!x<F!t|-5!t|1I!t|-5!zN@53!zN%6fI!u#+I!u83I!u8A7!u88K!u8B!zLP!,%6%5!,%655!,%6_5!,%6'5!,%6E5!,%6K56O4S9!s~$!,%9B!x3+7!x31L!x3-8!z1/!s|&L!wf+L!ww3L!wwA:!ww8N!wwD!th'M!th-9!yuA!+=/$5:!/,C%Q!'I6$27!ta3;!ta0<!tN5!yEP!,+I%5!,+I55!,+I_5!,+I'5!,+IE5!,+IK5:O4S9M!u&$!yEC!wI$O!wI-;!y3/!sj&P!xz+P!y33P!y3A>!y38R!,{`B!uN:!+6>$5>!/'B'!/'4$>!tD3?!tD0!/&y3!xlP!,/'%5!,/'55!,/'_5!,/''5!,/'E5!,/'K5!,/'$5!,/'B!sc9!'#]$5@fS!xQ+T!xb3T!xbAB!xb8V!,zLA!/&'%A!st3C!st0!/%p1!x8P!,11%5!,1155!,11_5!,11'5!,11E5!,11K5!,11$5!,11B23fW!wj3X!wjAF!wj8Z!,xd@C!sl3G!sl0!/$d/!w`P!,2_%5!,2_55!,2__5!$UH'5!,2_E5!,2_K5!,2_$5I!w`E[!wOAJ!wO8^!,x3:!#]2$!$2<1!$/j95H!$CP=!$C&E5I!$C&;!-$+H5LO1O8!$CT%!$C765M!#st&NO!#st-NO1S9O!$C:~!#sm2X!#ray5!#rCY75!$C,19P!#o3B!$Bj<9P!$Bj[Q!$AF&!$A#$!$@`$!$@A$!$?z$!$?J'!$?9&!,OW0!,WB25Y!x`%O!$CD&!$?\4!$?R&!%27%uO2S9QO!$?]~!$?S&!t5%!uL$X!s+$Y!s+$Z!s+$[!s+$\!s+$!$=K&!$=:&!uj09O!uQ8O!$=I;Q3uO4S9R!~53!$=4'!$<u'!$<^4!$<G>9O!$<G7!$<D'!}{JM!}{$!$<nQ5J!$<nU5K!$<n9!txJN!tx$!$=@$!$<y65O!#3u&S!#3u/SO1S9T!$<|~!$<|<!$$D3xO4!%JQ-!$=66u!$$@z8g!$='Zg!$='0_O2!$=$39U!$=$~!$=$N!$<e<9UQ!$<Jn!s+$V!s+$W!s+$XQ!$9v&!$9W'!$9F&!#66A[!#667Q8oQ8pQ8qQ!$8O$!$8E&!#4x%!$8E~!$8E,!$8;&!#6>,u!s+$v!s+$w!s+$x!s+$y!s+$!$66&!$5}&!#6>0T!#6>F!#6,uT!#6,85!#6,POO1O8!$7sI5L!$7sD5M!$7+$9V!$7s/9V!$7s,}!tnNP!tn$!$8;35N!t5&W!$8;/9W!$8;=5!',-&9X!#6N/XO1S9Y!&2X|7a!%{517G!&L2Iwf2Q91!$8=$!%ALE!$5p[!$3{Q6}!$3{M!%Bg:!&,TP!%B$'!tJ$!tL-74!%B+]!%x-<!z%%7h!&,J0h!yt,!zJ&NQ7z!s;$f!&+|-1!%BS'!|'+7Z!$T,+1NQ7Z!&,6$!-x['f7O!%BgL!%xS+5mQ!$5Y$!$5:$!$4s$!$4T$!$45$!$3n'!$3]&!#7_A]!#Fo?O2p+05[Q1D!$4&25U!%Czm!u$&!$3s%!#7N+!$3Y$!$3:$!$2s$!$2T$!$25$!$1n'!$1]&!#7N0Y!uH:!#7N~!tF%!#7N77!#7NPQO1O8!$3S2!$3I'!skJR!sk$!$3s~!$3sZ5HO4!$3p&!uCJK!uC$!$4B1S9ZeQ9Zg039Gp+05!+P`&SQ2XQ1h!#YS%J!#n'$h!s2'3!sJ-i!sJ1i!sJ7j!sJ1j!sJ2g03:gS9[Q1k!sO1k!ss31BQ1l!sJ1l!sJ7m!sJ1m!sJ-!sG%G!sG1!ur'O!#}w3!v$2K!v$-K!v$:K!v$-K!v$:K!v$-!sJ/!u{/K!u{-K!u{:K!u{-K!u{:K!u{-K!u{7K!u{-K!u{1!#`vO!-fA%5!-fA55!-fA_5!-fA'5!-fAE5!-fAK5!-fA$5O!#jjB!xs1M!xs-M!xs:N!xs-N!xs:N!xs-N!xs:N!xs-N!xs:N!xs-N!xs:N!xs-N!xs7N!xs-N!xs3!uU4O!uU-O!uU:O!uU-O!uU:O!uU-O!uU:O!uU-O!uU:O!uU-O!uU7O!uU-O!uU/!{HP!-h#%5!-h#55!-h#_5!-h#'5!-h#E5!-h#K5!-h#$5S!{HI!xM'Q!xM-Q!xM:R!xM-R!xM:R!xM-R!xM:R!xM-R!xM:R!xM-R!xM7R!xM-R!xM1!u/4S!u/-S!u/:S!u/-S!u/:S!u/-S!u/:S!u/-S!u/7S!u/-S!u/,!zTP!-il%5!%V%55!-il_5!-il'5!-ilE5!-ilK5!%W7$5W!zTI!x#'U!x#-U!x#:V!x#-V!x#:V!x#-V!x#:V!x#-V!x#7V!x#-V!x#/!ta4W!ta-W!ta:W!ta-W!ta:W!ta-W!ta7W!ta-W!ta'!y`P]!y`&[!y`6Y!y``\!y`+Z!y`F_!y`L!%Su$5[!y`E!wY/Y!wY-Y!wY:Z!wY-Z!wY:Z!wY-Z!wY7Z!wY-Z!wY,!t;4[!t;-[!t;:[!t;-[!t;7[!t;-!sG$!xlRa!xl&_!xl6]!xl``!xl+^!xlFc!xlL\!xl%_!xlE!w3/]!w3-]!w3:^!w3-^!w37^!w3-^!w3'!sm4_!sm-_!sm7_!sm-!sG&!wxNe!wx&c!wx6a!wx`d!wx+b!wxFg!wxL`!wx%c!wxI!ve'a!ve-a!ve7b!ve-bO1O3g03<?S9\!vjM!,xK%5!,xK55!,xK_5!,xK'5!,xKE5!,xKK5!,xK$5!,xK=f{Q9\!upD!%Tc%5!%Tc1|!wo&!up^!%Tc'5!%Tc=2T!up&i!upLbO4S9]!u&$!us5fwQ6!%Zh:5!+S<%5!+S<1{!s|$fw!ub^efw!ub&cO1O<S9^!sl$!0aRBwO8S9_!x|4Tf}f!%Z5'5!+Sj5S9`!v;:aO4S9a!u[$fwO3S9bO2S9cO2S9dO2flQ60Q9^Q9d!vE$!$d/D!uM/!0a#S!v8+h!sl-1S9e!#K3+!s8&f!#Co+!s8&g!#=G+!s8&hO?S9i!tR$!#7y0!sF&j!-v/8!#3N'!sM&kQ!0Ru6!sJ1lQ!0[P1S9mO2fh!v\$iQ9mQ8@!#Ul$!s[&!s3$!v8Rf!/_}$i!|3-1!u},!-ne$9n!u},!s8&oO?i2Y1!+1N$Y!tW'i!tWa!u@&dO1f0Q9nQ9oO?!t/1j!t/k!tz&!t9&!t609[!#Bu%cO1!s3$!t6i!u3&!t@$O?i2Z1c!tB$Zg03<Y!t1C!&Wt>p+05e!t&$!{L$!u1'!wT,!vU,!uO-!}U$PfgfIQ1=Q!$=JLb!$=J5Q7E!$yR1!&u3%1O2S9pO2Q35Q9p!$y^%!$1RDc!t24Q!sl$!$?~-gf2!$?h'f0!tH4!|=$q!tH&q!tH&p+053f3!'Sp$!$31Ld!t]4S9rQ!t+$!$z_3!tM&3O2S9s!tM&s!$zk%!#}<;e!t/2Q!sa$!ud/if4!ud4!tB34O2S9t!tB&t!tB&p+051f5!ui;!tW2!%_A2S9uQ!sy$!#~q1!%^[$S9v!tI&5O2S9w!tI&wQ1NQ9v!#~},BQ63Q!sF$!uJ/kf6!uJ5!t-%!#w]$S9x!t-&6O2S9!+?>%9y!t-$x!t-+p+04Gf7!#~}5!%_U&9zO1S9{!$#$,z!s>%|!&19_7UQ!&}j/65!t}&C!&}j239p+05o!&}jn!x<163Q!v>$8T!w%0mf8!w%-!#sH81!#s$B!#sHL0!#sH8=Q8BQ9]!#3+$!tm/f!$Jd9e!+4-c!+;/&L!+;@2!+48%!+:`'[O2S9}!+:PK2LQ1[!%lu&!sb$~!+4?6!#=Y$O2S:0O1S:!$-:,:0!s>%2!&;f~!&;fAEQ5DQ6QO!&;fA9}!+44u2!+44%:3!wM$[!+44$:4!wH:!w5$9~!+44-:5Q:1Q!v_~!v_D6Q!+44H:4!+44g:6!vb'!+44%]!+=P&!+44+:7O!+=KdL!+=K,L!+=K'1[!+:U$:8!wjC!+9%%!{w8!/4u%S:9O1S::!{w-9!s>%;!x>~!x>I!+=,C:8!{ws5eQ5fQ5gQ::Q:;Q!+9f+S:<!x[%:7Q5i!xJfH!#5b,H!#5]$4q!+B\A!xH'!x?8e!x?'=O1S:>!x?-=!s>%?!&Ix~!&IxG!#58C4q!x?s:3Q:4Q:5Q:>Q:?Q!}q4\Q!}`$1!&Nk'!%A]&0!$8y$0!%A]%!#Ek,9!#Et+9uO!$]z%S:!%A}&!%ym&!%GE%:A!#FN>!#Bt$!$RO-S:BQ8T!#B]$!%nr&!sq'CQ9{Q!#AZN!%_^6!s%74!'gL6!+Q?'5PO1S:DO1S:EO1S:FO2S:G!'gd0PO2S:H!s4'MO2S:IO3S:J!&{c%S:K!t43!si+:H!sr1OO2S:L!'?0+7sO3S:M!#LI%!st%N!st&!s/+!u32:DO2S:O!t0:NO2S:P!sC'I!'@L6!s/$7o!s+$pQ6nO3S:Q!tY&R!$9=-!t_&S!tV:EO2S:T!t9'OQ:I!s[-U!u<3!s/,U!s/4!sJ>K!sJ=K!s/OU!s/jS!t:@!$HB+O3S:V!vk/!s$QS:W!$Xq=!s+0CQ1Bf:O2S:Xf:!%Z',:Yf6!s5/Z!%Zf+!sY$8O2S:[!sY1\O4f1!';A$:!$JF-!t?57O2S:]!sd1^!s[,!sJ$9O2S:_!sJ/O4S:`O4S:aO4S:b!$ZVv95!%Yb,!v5$c!$ZaG:c!%[],!$h@$S:!'<s+S:e!%Z@v!tv%5pO2S:fQ6GQ!t|V:!%rd'Q!un'8O2O3S:gO3S:h!u:-i!u:C!$M~9!u:A!'K:-MQ6}O3S:j!s-&k!uK$f!uKIh!sS$j!u#-l!u#w!t6%!'Y~%~O2S:m!tnH!w5&mQ6[O3S:n!uQ0O7S:o!t|xd!vaT!%b8'O7S:p!tcx!xF%!vVI!vH&!xF/q!tc}!%e,+!vuG!tc/r!%fzw!':1$!'Qj&S:s!%zl:<O6S:t!'%y_!t#9=O6S:u!%h1x!{z&j!'2K'7!wEI!$x\%!'I>'!&ub-S:v!ty,!uI9>O6S:wO8O8S:x!%hB$S:y!s/%O8S:z!$ZS_Qi2[4__x7!s4$[i2\4__x8!s4$\i2]4__x!sn%]i2^5__x1!#\v$^!s+$!'+IC!s%8MQ1Kf6!#;{${Q35f9Q1Nf6!&=3+!sH%8!#>&$|Q35f:Q1Nf8!/LY$!'aZ&O2S:}Q5!'K;&!su$~!$\=$f9!sQ&7!sv$!',P$S;!%i|$!sG$:!sG&8O2O2f;O!&x#%f;Q8kO2S;1f:!sZ%2!sZ/31!sS2!sk%9!sk$!sW&3!sW+Q1Of6f7O2S;4!s,%5f=!sc+=Q1Ff5!&%%$;6O2Q;4!sg%7!sg07f8O2S;8!s,%9f<!sg+<!'Ws$;!%f\$;:!#fk&!'BV%!t?$;fA!vn'Q2ef<O2S;<fCO!$_`,1Of:!uJ$3iO2!t,&f<!s=%=!w-&;=fF!$_=1000S;>!s;5!sM7!%<:-!'NGF[!s+$\!s+$]!s+$^!s+$!&'m/S;@f0Q8TQ3bQ3kf=!#l$+!#Of&p,1S!#y0+!#gu%!#gk+!#xX+f9f<f>f?f@p+01Sp+01Tp+034p+036p+05lOG!#R2$i2_!+xy$2!#Q<$_i2`!s7&!}2%`i2a!s7&!}=%ai2b!s7&!#hx$bi2c!s7%3!#S/$ci2d!s7&!'xU$d!#Rb-i2e3Hi!&S+$e!#pjB!#l0$!#QB'3O2S;AQ5mQ8d!#n^;!&:^34O2S;!#Qx%8y!#WM5!&:;&;CO1S;D!#WM+;C!s>%E!#R=R!#39A!#K>$!#Q++OQ!#QK+;F!sE&!s/+!sN,!#Nr'!#Q@&:PQ!#Q;0;G!s[E!#Pb-7|O3O3S;H!si-I!tO'G!s/4!tjI!#P^-;J!ud6!s/&HQ!tF0K!tF=!ta5J!s/OI!sA=K!s84F!s/FI!sJ@!#P[-!s$]S;L!#PX'!#N0x:m!#L#S:n!#>'+;M!#?~B!#K}D!#JFD!#HjD!#GOD!#F4D!#Dq[73Q!#D%F!#AO,:u!#@|';N!s1'!#A+`!#@|$!#@t$!#@l$!#@c5!#@ZL8f9O2S;O!#@Z'8Q1Ff0!#=r%PO2S;!$q3$:}Q;0Q;2Q;3Q;7Q!#=J'2ef;O2S;R!#=E,!#=1$9f:!#=1&!#?^$f;!s=%<!#=1&SfD!#<\0T!#='F!#=$pS;U!#<z&f?!#<wI4!#<w8>f@fAfBp+01Up+01Vp+038p+05nOE!#<r$!#<g$!#<\$!#<Q$!#<F$!#<;$!#<04!#<%6!#;J1!&;f35O2S;V!$'%2!&;i%;!%%e0;!%%e+S;X!$sU$!$&Z1!&;[%;Y!&%]+1NQ;Y!s_-Z!#<W5!&;^&;[O1S;\!#<W,!s7$]O2S;^!#gq~!#9n$!#fc3!#eE+t!+#1%O!#:5+_!sfFL!s]+!s[&`!s[4O!s[7!s/%!#ft&6sQ!#fF-!sq&a!#9P&!tW'!s8,!s/+`!s/X_!sAF!utG!u6-!s8&Q!ve-!u?+b!sq4T!v;4LQ6q!s[0c!t`4c!smFIQ7a!sm0d!sd'!s/+b!sv3!sJ6!tK=!sA0!'dH';eO3!s$_S;f!#>1~1!+,7-9O3S;g!#c@Y;g!&Au1;!&Vh+!#Tqb!#:kGB!#TPSQ7Vf9!#4[$9Q!+7F%;iQ!#O3zj!#O3-A!#9:I6!#9:8@fBfCfDp+01Wp+01X!#9:&3:p+060!#O3&!#9?`63f7!$8+$8T!$7n8S;k!%+;~Q28Q:@O1S;l!%-M%!s+$3g03>0S;m!}$$XQ69Q9rO3S;n!-0v0eQ;m!$P76dO4S;o!sR2i2f4Ap0!+jw$fi2g4Ap2!%SY$gi2h4Ap!,MQ%h!$8uj5J!$8u15J!$8u1!,LW$!0+]$;pO2S;q!,LTLJQ;p!$9&%!sb%rO<!$4r~!$4rF!,LT-!tc%s!#3p'!$&L9;q!,ElvJ!#~K$;tQ35Q;p!$8^$;u!,El9!vi$;r!$8^-;v!vj~!vjH;s!$8^H;u!$8^g;w!vb'!$8^15J!$8^';x!$3:d5J!$8^+!s2$!{z%;p!$8^$;y!wjC!$8^+!$55$!wg~!wgH!$8/C;y!{Hp!$7j&;x!$7jj!#4W+H!#4R'2e!}w&z!,SSB!w_&O<!$4L%!$7F~!$7FE!#3xEz!#3xr;tQ;uQ;v!ux&!|Y4\Q!|H$!#@#'!&QX'!$7F+8!#Se$@Q5mQ:AQ!$6>&!$6+|!$-4?:Z!%_s/!$,>2!s+$!%`$&4Q:\O4f2Q:`O4O4S;{!#FEB!$&~~11Q1V!#Q%$|!#FiZ|Q:gO3S;}!#Fl,~!#{L|;|!tqH;}!#{L2<0!tcw!t6&!#~nN!u8+O7S<1!vHxd!vHT!$&8-<2!#Ks+!#yq+<3!#K~~!#K~-Q!#rI<K!#rI~i!#qL%!#rI$ii2j!s7&!ub%ji2k!s7&!um%ki2l!s7&!#rI$li2m!s7%4!#62$mi2n!s7&!#rI$n!#5e-!ud$!#J~$!#ql'!#q?,;DQ!#phs!#jR,!#4$D!#i7D!~GE!}+E!{iE!zN-!#g8~!#g82Q!#cl9K!#cl|i!z#%!yt%!yi%!y^%!ySAVQ5mQ!#bi,;ZQ;\Q!#aav!#Yw,!yVF!#XC+!#3C~!#3C2!#VY;K!#VY~!x+]!#V3~GQ!#V'1Q;mQ;n!-_K0e!s;$o!s;2i2o4Ap0!'ty$oi2p4Ap3!#UY$pi2q4Ap!,{\%q!#UYkK!#UY2K!#UY1IO2S<4!#ULLKQ1I!$gP&!sb$5!#UL~!#ULN6T!#HGB<4!#UAvK!#UA$<6!vv$I!#UA$<7!#PU9!v^$<5!#UA-<8!$fy~!$fyGT!#UAH<7!#UAg<9!vb'!#UA2K!#UA'<:!#UAeK!#UA,K!$fy+I!#UA$<;!wjC!#UA~!#UAO!wg&!#UAC<;!#UAw<:!#UAkK!#UA,K!#UA'!#3Q$<!#UAB!w_&!#UA~!#UAN!#3xE<!#3xr<6Q<7Q<8!ux&!|Y4\Q!|H$1!#UA'M!#UA3;!#UA~!#UAS!#UG%Y!$ZZ-!+Ys/<=!'84'7if5Q:\O4O4f:Q:aO4S<>!#UD~!#UDCrO2S<?!#U?Y<?!$YD+8fO3O3S<@!#PC,A!#UJ|<?!t|H<@!#UJ3B!tcw!t6&!#UJN!u8+O7S<C!#UJ|!vHP!#UJ/D!#UJ7E!#UJ~!#UJIM!#I,-m!#UJqr!#TM%!#UJ$ri2s!s7&!ub%si2t!s7&!um%ti2u!s7&!#4{$ui2v!s7%5!#6;$vi2w!s7&!#UJ$w!#5n-!ud$!#UJ~!#UJ?!#4-D!#UJD!~GE!}+E!{iE!zN-!#UJ~!#UJJ!zB?!#UJa!-IW$s!yt%!yi%!y^%!ySA!#UJ~!#UJ;!yVF!#UJ,E!#UJ~!#UJI!x#?!#UJf!x+Z!#UJ~!#UJ;!/5R-!#UJ'!s;0i2x4Ap0!+%/$xi2y4Ap4!#UJ$yi2z4Ap!-Ra%z!#UJkM!#UJ2M!$'}4^O1S<FO2S<G!#URLMQ<F!#UR%!sb%H!$'x~!$'xT!tc%!-7bBQ<G!#U]vM!#U]%JQ35Q<F!#U]%K!#Pq9!vi$<H!#U]/L!vj~!vjH<I!#U]IK!#U]hM!vb'!#U]2M!#U]+N!#U]eL!{z,!s2$!{u%5^!yG&O!-ORB!ws&!#U]~!#U]H!-OO$!{HFO!#Q,sJQ<KQ<L!ux&!x%4iQ!wpg2H!#4l,H!wp+2e!wp&P!#UwB!wp-!#Uw~!#UwJ!wpFP!wp}!#Uw$!wp3\!wp%1!#Uw'O!#Uw3A!#UwpQ!#A@=!$M/1!%;:':FO1O2S<Q!$M?+:PO3S<R!$M7&<!%55&!s/>!$Oi5T!sn$!sk+T!sP3!t@/!$PD16sQ7GO3S<U!$Lj$!si&V!tD'!s/+T!s/4!sJ>S!s/jT!s/j!t:A!$gOh!#[UC!#[[%_f9!#[[,9Q:[!&k+1!$27%9!s]'!%8O27i!sh2!t#&]!s=/!s$%S<W!#\8~!#\8B4AO2S<X!#\8ZX!,|Z&!/X$$<Y!#W-,Z!#\5}X!#XkHY!#\53[!tcxn!tcUm!tc-\!#\5}!tcO!#\5/]!tcC!$mB}!%2`<;O6S<^!%2`^!u~@!,l+$6!$:`,<_!u\D!$np,t!#X/+!#_a+`!#SDw!$nlLM!,RD$8!#<W$8Q1Nf5!-X,$<aO!%0E%!$o&/!~+$2O2S<bQ5mQ!%0',3@!%/|+<c!%/H+9Q8k!%/0$S<d!s:&:!sT$!%/J$S<e!sS/!%/u&S<f!s:&;!sS0g!sS&;5!%0C/!%/T-<h!sJ'9!sJ0!uN%i!%/D&<j!uT$;f@!u^&<Q1Kf<!%1&$Q;=!$pR0!s+MS<k!$^Mc!,'V,T!#dY%!+@U&!#XE&!#X<$!#dO_!#]8%i2{!#cR%!z?%{i2|!s7&!zJ%|i2}!s7&!#d>$}i2~!s7%6!#DZ$~i30!s7&1pB2130i31!s7&2!s7$1!#DF-!z^$!#dOn!{K?!#>i$!$kB7!#BW/l!#?;&l!sY?!$k&'!#BR1m!s[F!%VO,7H!#?`'!sf%n!tL'm!s/4!tg>TQ!#EU,o!sE4L!tH4!-$s-o!tQ0!tN=!ti5o!s/On!sSOl!s/Fn!sJ@!#D>q!#BbD!#jlE!#@~C!#?cD!#>HD!#=,~!#=,+!#;;O<^!#;;4!#;6w!#;,F6!#;,/6Q;PO2S<pO2O2Q<bQ<cQ<eQ<gQ<hQ!#8i%RQ1Kf;!#9p$Q;SfB!#8_X!#8V^f0Q8Tf?!#8M?!#nZUC!#8H$!#8=$!#82$!#8#$!#7t$!#7i$!#7^@!#nZj!x#?!~4%!#Rh>!${}-!%#[1<q!sfFH!%#[1<r!#3Q&!s/+q!s84!s/bq!sAF!u24!#V--!u2,!#7r'pO3S<s!u@0t!siF!#8o3!%iP+tO3Q!sx'!s|-u!ty4u!s/4t!s/Xq!sA@!#7}~!#7}8!#u;,!#Hu~!#HuJQ7V!#4o+!$|j$Q!#E@uA!#3q?!#vLZE!#3vd!#vL~!#vL;!+ar'@!#vL,!s;0i324Ap06!u3$2i334Ap5!s4%3i344Ap!/J@$34!#vLkO!#vL2O!#vL05sO2S<v!#vDLOQ5s!/B[&!sb$w!$Lp~!$LpOK!#h}Cv!#v9vO!#v9%xQ35Q5s!#v9%!$vG:!v^$<w!#v9/z!$Lp~!$LpGK!#v9I!$vJgS<{!vb'!#v92O!#v9+|!#v9hO!#v9,O!#v9'!zy%}!#v9B!ws&!#v9~!#v9N!{HF!&=5s<xQ<yQ<z!#v9&!x%3iQ!wpg2H!#4Y,H!wp+2e!wp&~!#v9B!wp-!$M2~!$M2K!wpE~!wp}!#v9$!wp3\!wp%!#>b'!0>f'!#v:,H!$M3~!$M36!#C;$!&,/P!&-gj!s/b!&-gjKQ!&->_=0!#t>7!$PF,!s+%!{+&f:!#t6$!+b#0:!#t1=:Q:_!$Q$$^!#sr%=1!$Q+~!$Q+C!-+2$^O1S=2O1O2S=3!#t#Y=3!%$F+!sr%O3S=4!#k}+=5!u>C!#t+\=!-KPH=4!#t+2=6!tcxn!tcU!#t+,=7!tcxd!tcT!#t+-=8!#pb+!$Q;+=9!%L_~!%L_[f5!%L^+!#p`+!%yv-f9O2S=!%x6$=;!#pb0f:O2S=<!#pd&==Q5mQ!#pS+f;!#o}'=>!sA$!#pA'f<!sA,?!#]h%!%vXI=@!#Pbc!%NK5!$Tf0!1%P/!#o7m!$HC-!#Pi5i35!#nR%3!s7$5i36!s7&4!s7$6!#<p-!x]$!$T4~!$T44!#94$!%p05!%q;=!%qD=!%ov'!%r4OF!s/O!%q;=K!s84!%s,aJ!#[LjS=A!#<N'!#;>D!#lND!#9HD!#8,D!#6jD!#5O,!%nr~!%nrZ!&0E&!#jp%=;Q==Q=>Q!#4-+!%m[~!%m[9!$ZF,!#3zB!$Z@a!#]`9!%%C$!#3_<!$Z@~!$Z@0!|S&!%h>F`!s/j!%iRN!%gyG!%i[7q!~7,!#hr$=!uc4!s8,!%h-=b!s/4!%hRFbQ!%h?c=C!#4<N!#he+!#A&~!#A&X;iQ!#>}~!#>}$A!~%D!$`Bf!~-Z!#ht~!#ht:!0m30!#hu&!s<2i374Ap0!y5$37i384Ap!$1U$38i394Ap1!s4%9!#hvkN!#hv2N!$`D32wO1S=DO2S=E!#h~LNQ=D!#h~%!sb%F!$`D~!$`DT!tc%G!#[uB=E!#i1vN!#i1$=HQ35Q=D!#i1$=I!#dE9!vi$=F!#i1-=J!vj~!vjH=G!#i1H=I!#i1g=K!vb'!#i12N!#i1'=L!#i1hN!#i1,N!#i1'!yG%M!#i1B!ws&!#i1~!#i1N!{HFM!{Hs=HQ=IQ=J!ux&!x%4iQ!wpg2H!#4l,H!wp+2e!wp&N!#i1B!wp-!#i1~!#i1J!wpFN!wp}!ux$!wp4\!wp%1!#i1'C!#i14D!#i1~!#i161BQ!#eR9!s+6CQ1Bf;O2f;!$Z/,!s2/!$Zv0!sb/:]!sO0!#f70;!t;67if;Q:XO4!/]+-!#fV1:[!tX2!s=&_!s=/!#fm&O!#fm~!#fmC`O2S=P!#f`ZP!s/&!%h-+8O1O2Q92!#Gv$Q!#ad,R!#fk}P!#cIHQ!#fk3S!#fk}!tcP!#fk-T!#fk}!tcO!#fk/U!tcC!$[q~sQ!&f7]73Q:w!&JsO!$]-9?O6!$G+4S=V!#Ocxi3:5__x11pB013:!s;$!#ivX!#iy&7!&JM$!#ig%7!&e%2!&`w%5f;!$Zx$1N!&c#$!s$%S=WQ!&d}'!&cl/N!&be$!$[{+=X!$ZU&1!&bp/=:!$[X$O2S=!,v7$KQ<i!&c|/=<!sI,ZQ!&ct';9!sL0!&ca-=[!$[C%B!$[C&fD!$[<$G!#]|O!s++S=\!#S?h3:!#SE@=!+Ck-!#SB-2cQ2b!#kGaH!#?&,!$=8?!%`s%!#k1~!#k1@1BQ!#g+-O!#g+e!#9aC!#8FD!#7'D!#5hq!&qv&!#gt~!#3P5!#3GL!#v&&!&WT%=WQ=XQ=YQ!}^%!}=&R!}=$;SfE!}3Y!}&q!#hC-!|yE!#hFUF!|te!#hF~!#hF01BQ!#cg-O!#cgNV!zO~!zO1B!#:yVQ7V!#:z+!$Mi%!#7m~!#7m-A!yrG!#d7Z!#7me!#d7~!#d7;!v0,d!#d7,!s<1i3;4Ap0!yc$3;i3<4Ap!$nw$3<i3=4Ap1!s4%=fJOOQ9hf9O6Q9gf=O6Q9ffAO6Q9efEO6Q8@!xy$lp!'jT&!y-%SQ1Bf0!'r>A!'pO%!'r;<!sG&!w}'O3S=]O2O2i3>1z!{$$>!tO'm!tO6!te&dO!5KQ/S=^!tq0!tM-!t+%!t#1G!t#1!sc-!tC&d!u:7f!0:^,!'t?$!s|&60!tj0cO!5M=;!sE+!t&,S=_!vA+!sE+!v</`!'i;$LQ60Q=_Q=`p+05Hp+05GO4O4Q9lf0O6Q9kf1O6Q9jf5O6!s?$60Q9_Q9cg03?:!#[~]AQ9a!'`e+!v=$fwp+05_fgfI!#e'e!#4++!/%X5!s+%!$=h&!,y#3!#V5-!04G/!+ghI!#\TB!,tY-!#?fB!#Ux@!#U1$FQ92O3g01TQ!s9'!/%c$S=a!t53!svAFQ6GQ!s[+!#@sV!w?1~!zE'N!+fL$Q1N!/lp$O3Q1Kf!s6$3!-H11!#8_=f0!3]f'!&jz$!#7h%;]p+041p+045O6!#77,!#`&`D!{U$`Q9bfnfg!#[V&O4O4i3?3Klb!}b$?i3@3Khs!s3$@!0B\'!#7W$10!0C123A3Kw!sS%A!sSEB2K!sR%B!sREC2Kh!sR$C!sRED2Kp!sR$D!sREE2Kw!sR$E!0E11!sR0212Yi3F2FGpB213Fi3G4HGR'!s`$Gi3H3_H5!s3$H!sm?!tA%I3_H4!sS$I!sSEJ3_H3!sS$J!sSEK3_H!#6b$K!sSEL3_H!#U3$L!sSEM3_H!s3$3M!sSC!s+$!vl+1!vl9Gi3N3Hag!sy$Ni3O3HB!u0%O!s`+0!wN;P3Hms!wO$P!ss'Q3Hfr!sf$Qi3R3HB!wa%R!ss?!t{'3P!uIH1!sL7123!sL12!sL=i3S1e!u,$Si3T3HCF!s3$Ti3U3HLc!s3$Ui3V4Ap0!$#D$Vi3W4Ap0!#BA$Wi3X3_H7!u&$Xi3Y3FP!zz%Y!x/EZ3_H6!sS$Z!udG!{-Ep!{#J[3FS!tt%[!syHJ!sLH!{FF\2FP!sR$\!sxHL!sLH!{dR!tl=]2FS!sx$]!sRE^2FK!sR$^!sRE_2FI!sR$_!sR'!}8=`2SB!yp$`!u+%i3a2H8!sd$a!t8Eb2!zI&b!sREc2!z;&c!sREd2!#6I%d!sREe2!#6H%e!sREf2!#6G%f!sREg2!#6F%g!sREh2!#6E%h!sREi3RTC!sS$i!sS?!we%j4Wlb!#5>$ji3k3HHI!s3$ki3l3HK!#3D$li3m2A!wO%mi3n2A!w/%n!t-+!#;A;o2A!w/%o!sREp2A!w/%p!sREq2A!w/%q!v/Er2A!w/%r!sREs2A!w/%s!sREt2A!s2$3t!w-Eu3HIN!sS$ui3v4HOUT!s4$v!uaEw5Hstrm!sU$w!tdEx3HPB!sS$x!sSEy3HHD!sS$y!sSEz3HPV!sS$z!sSE{2HW!sR${!sRE|2H!#4V$|!sRE}3Hs!#BW$}!w<E~3Hol!sS$~i403HaopB0140!w;D414Eout!sT$1!sTE23E!'K#$42!u8D432Lh!sR$3!sRE42L!uc$44!sRE52Lw!sR$5!v7D462HC!sR$6i473HGR!s3$7i482MF!s2$8!t?E93HAG!sS$9!sSE:3HR!z$$4:!sSE;3HR!tn%;!sSC!wcE<2Z!xe%<!sRE=2Zi!sR$=!sRE>2Zs!sR$>!sRE?2C!xb%?!usE@2C!xb%@!sREA2C!xb%A!xbEB4HGR!s`$4Bi4C2MP!s2$C!t4ED2M!}V$4D!sREE4Hag!yY%!#@0D4F5Hpend!sU$F!sUEG5Hlen!w<%G!sUEH3Har!sS$!#MHD4I3Hsc!sS$!#EG'!#@d;4J4Elb!tV%Ji4K3E!#Qt$4K!xyEL3E!#Qt$4L!sSEM2H!}Q%M!sREN2HB!sR$N!u6+0!u6;O2P2!sR$Oi4P2P1!s2$Pi4Q3P!'b~$4Qi4R4Hsp!v1%Ri4S5Hroom!s5$Si4T3HBI!s3$Ti4U4Hre!#6+$Ui4V3HA!xp%Vi4W3HD!sN%Wi4X3!sw'Xi4Y3ra'!s3$Yi4Z1X!s1$Zi4[1!t3%[i4\2m!ti%\i4]4reg!vW%]o").
Qed.

(** * CLEAR_HASH's __asan_memset(head, 0, 2 * (hash_size - 1)) at the kit's DI level (U's Defl6w_3.call_msg) *)
Hypothesis AMSET : asan_memset_run6aFk.

(* 2-byte cells of a range whose first k cells were zero-filled (U's Defl6u_4b.cells2_filled0, as an agreement) *)
Lemma cells2_zeroA : forall (m m' : word -> option byte) (Fc : franges) P n f k,
  cells s6a_segs m P 2 2 n f -> filled m' P (P + 2 * k) (ms_bb 0) -> agree_out Fc m m' ->
  (forall x, P + 2 * k <= x < P + 2 * n -> ~ in_franges Fc x) ->
  0 <= k <= n -> 0 <= P -> P + 2 * n <= 2 ^ 64 ->
  cells s6a_segs m' P 2 2 n (fun i => if i <? k then 0 else f i).
Proof.
  intros m m' Fc P n f k Hc Hf Hag Hd Hk Hp0 Hpn i Hi.
  destruct (Z.ltb_spec i k) as [Hik|Hik].
  - unfold cell. cbn [rdn Z_to_le_bytes].
    rewrite (Hf (zw (P + 2 * i))) by (rewrite u_zw_small by lia; lia).
    rewrite (Hf (bv_add (zw (P + 2 * i)) 1%bv)).
    2:{ unfold zw. rewrite Z2bv_add1. fold (zw (P + 2 * i + 1)). rewrite u_zw_small by lia. lia. }
    reflexivity.
  - apply (cell_agree_out s6a_segs Fc m m' (P + 2 * i) 2 (f i) Hag); [| lia | lia | exact (Hc i Hi)].
    intros x Hx. apply Hd. cbn in Hx. lia.
Qed.

Lemma call_amsA : forall regs m1 m X (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' -> rwin m HD (2 * hs) ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 10 = zw HD -> getr regs 11 = zw 0 -> getr regs 12 = zw (2 * (hs - 1)) ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memset) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (set_head X (arr_fill (ds_head X) 0 (hs - 1) 0)) /\ AF m'
    /\ getr R 2 = zw spc /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ agree_out [(HD, 2 * (hs - 1)); (spc - AM_STK, AM_STK)] m m'.
Proof.
  intros regs m1 m X ra' spc HDI HAF Hret HRW Hspc P10 P11 P12 P1 P2.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & _ & _ & FHD & _ & _ & _ & _ & _ & _ & FHDw & _).
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as M4. unfold ZRF in M4. cbn [nth fst snd] in M4.
  unfold mapped in MF.
  apartF 0%nat 4%nat A04. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  destruct (AMSET RNG m regs HD 0 (2 * (hs - 1)) ra' spc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M4; lia)
              ltac:(intros Hn; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H4 | lia | lia | lia | lia]]
                      | apply (asan_win_rwin m HD (2 * hs)); [exact HRW | lia | lia | lia | lia] ])
              RTC HMI ltac:(unfold AM_STK, HIGHMEM_LO; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FHD | lia | lia])
              ltac:(intros Hn; eapply wsr_subK; [exact FHDw | lia | lia | lia]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hfill & Hag & HSW' & HGR' & HMI').
  replace (zw A6A_ASAN_MEMSET) with ((waddr! AddrA.f___asan_memset) : word) in Hms by (apply bv_eq; reflexivity).
  (* the stack window's shadow is zero before and after, so only the window and the head range changed *)
  set (mm := DflA6a_9.mfrA [(HD, 2 * (hs - 1))] m m').
  assert (HSWm : stk_shz0 s6a_segs mm spc 4096).
  { unfold stk_shz0 in *. eapply shz0_agree; [apply DflA6a_9.mfrA_agree | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia]. intros x [Hx|[]]. cbn in Hx.
    pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & A4 & _).
    unfold amem_rng, SHB, HIGHMEM_LO in A4 |- *. lia. }
  assert (Hagm : agree_out (stk_out spc 4096) mm m').
  { intros x Hx. subst mm. unfold DflA6a_9.mfrA.
    destruct (DflA6a_9.in_frbA [(HD, 2 * (hs - 1))] (bv_unsigned x)) eqn:E; [reflexivity|].
    apply Hag. intros Hin. destruct Hin as [Hin|Hin]; [| exact (Hx Hin)].
    assert (Hin' : in_franges [(HD, 2 * (hs - 1))] (bv_unsigned x)) by (cbn; left; exact Hin).
    apply DflA6a_9.in_frbA_iff in Hin'. rewrite Hin' in E. discriminate. }
  pose proof (stk_out_tighten mm m' spc 4096 Hagm HSWm HSW' ltac:(lia) ltac:(lia) ltac:(lia)) as Hagt.
  assert (Hag2 : agree_out [(HD, 2 * (hs - 1)); (spc - AM_STK, AM_STK)] m m').
  { intros x Hx. unfold AM_STK. cbn [in_franges] in Hx.
    rewrite (Hagt x ltac:(cbn [in_franges]; unfold AM_STK in Hx; tauto)). subst mm.
    apply DflA6a_9.mfrA_out. cbn [in_franges]. tauto. }
  set (Fc := [(HD, 2 * (hs - 1)); (spc - AM_STK, AM_STK)]) in *.
  assert (HFG : forall x, in_franges Fc x -> in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X)) x).
  { subst Fc. unfold AM_STK. intros x [Hx|[Hx|[]]]; unfold DeflKit6a.GDo; cbn [in_franges]; lia. }
  assert (HFM : forall x : word, in_franges Fc (bv_unsigned x) -> m x <> None).
  { subst Fc. unfold AM_STK. intros x [Hx|[Hx|[]]]; [apply HGR; apply M4; lia | apply MF; lia]. }
  clear_aparts.
  exists R, m'. split; [exact Hms|].
  split; [| split; [| split; [exact R2 | split; [exact Hfr | exact Hag2]]]].
  - split; [| split; [| dsred; exact (conj Ews (conj Ehs Elbs))]].
    + eapply BR_agree_far; [exact (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) | exact HB | exact Hag2 | | | | exact HGR'].
      * subst Fc. unfold AM_STK. intros x [Hx|[Hx|[]]]; unfold DeflKit6a.Fd, ZRF; cbn [in_franges]; lia.
      * apartF 1%nat 4%nat A14. apartF 0%nat 1%nat A01.
        subst Fc. unfold AM_STK, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; lia.
      * apartF 4%nat 5%nat A45. apartF 0%nat 5%nat A05.
        subst Fc. unfold AM_STK. intros x Hx [Hin|[Hin|[]]]; lia.
    + dsred. unfold RZ.
      split; [apartF 2%nat 4%nat A24; apartF 0%nat 2%nat A02;
              eapply cells_agree_out; [exact Hag2 | subst Fc; unfold AM_STK; intros x Hx [Hin|[Hin|[]]]; lia
                                      | cbn; lia | lia | lia | exact Cw]|].
      split; [apartF 3%nat 4%nat A34; apartF 0%nat 3%nat A03;
              eapply cells_agree_out; [exact Hag2 | subst Fc; unfold AM_STK; intros x Hx [Hin|[Hin|[]]]; lia
                                      | cbn; lia | lia | lia | exact Cp]|].
      split.
      { apartF 0%nat 4%nat A04b. rewrite arr_len_fill, Lh. rewrite Lh in Ch.
        pose proof (cells2_zeroA m m' Fc HD hs (arr_get (ds_head X)) (hs - 1) Ch
                      ltac:(replace (HD + 2 * (hs - 1)) with (HD + 2 * (hs - 1)) by lia; exact Hfill) Hag2
                      ltac:(subst Fc; unfold AM_STK; intros x Hx [Hin|[Hin|[]]]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as Hz.
        intros i Hi. rewrite Defl6_5b_free.arr_fill_head_eq by lia. exact (Hz i Hi). }
      split; [apartF 4%nat 6%nat A46; apartF 0%nat 6%nat A06;
              eapply zsl_scalars_agree; [exact Zs | exact Hag2 | subst Fc; unfold zsl_SIZE, AM_STK;
                                         intros x Hx [Hin|[Hin|[]]]; lia | lia | unfold zsl_SIZE; lia]|].
      split; [apartF 4%nat 8%nat A48; apartF 0%nat 8%nat A08;
              eapply zsl_input_agree; [exact Zi | exact Hag2 | rewrite Ein; subst Fc; unfold AM_STK;
                                       intros x Hx [Hin|[Hin|[]]]; lia | lia | rewrite Ein; lia]|].
      split; [apartF 4%nat 7%nat A47; apartF 0%nat 7%nat A07;
              unfold zsl_outA6a in *; eapply cells_agree_out;
              [exact Hag2 | subst Fc; unfold AM_STK; intros x Hx [Hin|[Hin|[]]]; lia | cbn; lia | lia | lia | exact Zo]|].
      split; [| unfold CST in *; rewrite arr_len_fill; exact HC].
      unfold RZmisc. split; [exact (trees_rod_clear_agree R6a Fc m m' HRC Hag2 HFM)|].
      split; [refine (rom_agree6a ROM Fc m m' (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) HRD Hag2 _);
              intros x Hx; apply (GD_img _ _ _ _ _ _ _ _ _ _ _ HH x);
              unfold DeflKit6a.GD, DeflKit6a.Fd, ZRF; cbn [in_franges tl];
              subst Fc; unfold AM_STK in Hx; destruct Hx as [Hx|[Hx|[]]]; lia|].
      split; [eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag2 | exact HFG]]|].
      split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
      intros x Hx. apply HGR'. apply HGR. exact Hx.
  - eapply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA Fc (ds_strm X) m m' HAF Hag2 HFG). lia.
Qed.

End Walk.
End FXG.
