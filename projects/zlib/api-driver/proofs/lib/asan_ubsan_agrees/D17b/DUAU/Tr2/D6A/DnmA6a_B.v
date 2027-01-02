(* Composed walk of deflate() for the gzip header comment stage, part 5: the flush block (the loop head with a full pending buffer, the HCRC_UPDATE crc32 call and the inline flush) up to the join. *)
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
Ltac2 kr_t_DnmA6a_B () := KReplay.lz_vm "#$1JI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z!sD/!tt24list00C<!trZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!uL25Logic3and00C9!tGZ2E17BitsLib2BR!u6n6Segs6a8s6a_segs!z_>Z!z:I1!w|yFdC56Stdlib6ZArith6BinInt1Z3mulC!{5x>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!}b82eq00!wZ~_!yb$!t-x<ds_hash!t1%!|?;2l!sB=3sub!sC=ad!}==6of_natC!#9q;lengthC8!uoZ7CatExec6wbytes!#6J^:SymEx2Expr2zw!~5x8dsh_roml!#9coKBase6a;rom_local6a!u~_6MemRel5cell!vo`8DSLayout8p!#3z%K!xu;3nat!#9@-!sE71!|+l6ZIface7arr_len!s~xget!vZh6p!#6N$!srjhead!sr`Z!sr&;zsl_scalars!tkkstrm!tkh9zsl_input!|wn<DeflBlkApi6a:zsl_outA6a!#30w6RZmisc!t&x3CST!v6{5rod!#4,g9!s7$_o!x1p!uz-GDo!ttf6mappedC!#IT7notK!#N1B2!#4'r3arr!#?,x8cs!|b&!t,x:cs_out_!#Dk{<cs_avai!}n$!#LA?!#Ktx<region_facts!#B+<pow!#C&=!#9Kh=p_pending_buf!#6qg6zp!}c$!srg5zp_in!wKn:!wK&A6a6dka_frK!#T>;!xky;BR_st_fram!#H534Znat5Nat2Z9is_nonneg!xr<>pow_po!sN'!#Ks74True00!sj<:pow!sf&K!#L[:1!#Z#;:comparison!t2>7!sL%eK!#Zn@2I4!sg&9micromega:ZM!s1';!s|%!wM$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@!vP7!sD,!vB75Tauto8GFormula08I!uiC7!sQ'0C!su;5eKind!#`<<uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#Ku<!ur%!t[F4!t[I3!wK<8B!uq&C!zZ@CZ!sT$Checker_sou!x$?bool!#hd-!sF81!t@A=!t@0C!zp<4find!vGE3!#T=xapart_ij!tn6;ZifyClasses;rew_iff_rev!#Cq2Peano2lt!siB5mkrelI!#R??0!#8g=6inj_lt!~w@1!#XL_FillWinMem5!v5$!u_,5Lists7ListDef3nth!yR=pro!#iI^3D6S@!#Jn,_free:zr_!#Ar$sK!tGA1!#IIeAcells_write_other!#4RE5!sJF3!{ME!#3|E7!#39H!#6WF6!#co8or!#7]7!#;Z75!sOK7!#DGgA!#Vs,!#B&%!s}g8zsl_SIZE!#O-78eq_ind_r!sD86!sD%!#d/<to_na!#MJy9!#MJ$p!#HFaTreesRodBtrees_rod_clear_wr!#HSn!t5'6a3R!#Uz`7RomRead<wr_ok_!#fzd!sw':!sw%reflC!#}O?;bv_unsigned!#JOxrom!sM%!#YEg@!s7$_out!vLf!sz&>!sz,!vO$!ttfsub_franges_here!szf:in!sy'!#^3z7zrh_img!#6rE2!#6r75False!#;~a3DS68ds6!#4x$!#<po3ZRFC>!v[l8DnmA6a_B3FXG4Walk=!zS%!#n}$D!xdf=!#`#$!{S'!#se[StoreOk<!tn&grows".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_S. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflIfpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require KeepA6a.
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
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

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
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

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

Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
  ltac2:(KReplay.run1z (kr_t_DnmA6a_B ()) [] "#'n9p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004CS1=g004aS1>Q1:O1g005AS1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006YS1@f4f3f2O<g0087S1Ag008RS1Bg009YS1Cg00;4S1DQ!uQ7;RS1E!s7'E!s%7!sA+!ux&FO1!s$3S1G!s;7HQ!tC7!su'GO1S1I!s\5J!s\:EQ!sT7Kg00<7!vD>O6S1L!vj1g00=OS1Mg00=lS1N!sW$O1!tF$!xN$OO2S1Pf4f3O;Q!vo$?QS1Q!w^JQ1@f5f4g00@iS1Rf3!xH$BIS1S!s2&CgS1T!s2&EES1Uf3O1O?!t9%FcS1VQ!y1$G=S1Wf3O1Q1W!ts&O3Q1AQ!sG'H]S1X!sG%X!sG-VQ1=Q1N!s?%!uU'O3O2O2O2g00J@S1Yg00J\S1Z!u-$Q1@O2S1[f3O2Q!sB$K9S1\!u<$KVS1]g00L6S1^Q1:f3O2O1O2!s_$O2Q!zoLQ1@g00LVS1_f8g00M^S1`f5O1f4O3Q1_f7Q!s6,f6O<!|E%!s+%f0Q1BQ1CQ1HQ1JQ1KQ!xE3Q1Pf6f5!wy$Q!wtP8f7Q1Rf6O1Q1S!s,%T!s,%Uf6!w`&!vt'W!s?%!wV6Q1X!sB%!wQ76!wQ7!twT9f8Q1Rf7!tw%!s,$T!s,%Uf7!tw47!tw>7!tw;7!tw5Q1YQ1[f7!s0&\f8Q1]Q!xz%7!xz]Q1_f<Q1`f9O1f8!xp%;!s6-f:!xp5!vKO;f:Q1Rf9!vK%!s,$T!s,%Uf9!vK4:!vK>:!vK;:!vK<:!vK+;!vK,:!vK0g00Nh!uFC5flushp,2ra!uS/p,2HHO<g00PF!si%O1f4!v>Q@f?Q1Rf>!v>%!s,$T!s,%Uf>!#4>+QfS1aQ1Cf@g00RoS1bp,1pO!#6,$!#4r$T=S1cg00T\S1d!s8$U;S1e!vC$Rf?O1!uc$VSS1f!s:/O7!w+$!t'+WkS1g!t'-2!#9j'hQ1c!s%$d!s6%iQ!t+&S!sp%Q!t#&S!t#9Y7S1j!t#'hQ!se,T!se1T!se-g00ZCS1k!sj'[TS1l!sj%!vn&1SQ1U!sX$6!sV%\`S1m!sV$!sH$!sD'4!sD%]oS1n!sA23!sA%_RS1o!x$NAf@!sh'<g00`nS!sQ$ds!vy&!v#&!uG&!sQ'5!#3{$!#4%&!}`RBQ1`f?O1f>!}`%A!s6-f@O<f0!w7&BQ!y83!x$'!w<'RfA!w</!s5&!w{/CQ!xw,!wv/SfB!x]1B!s`6!xX:!s`0T!s`0k!s`&!xN7B!xN&Q!xI%C!x-+B!xI&Q1n!s<2!#3C$!x?ODfC!sc'<Q!x:-B!x:%!s,$!u%$!sL'!x:2!ut'D!vV<C!vV1C!vV3D!vV<!s`0T!s`0k!s`&!vV7C!vV1D!v@+C!vV-!s<1!vVUEfD!sc'!vV0C!vV%!s,$!u%$!sL'5!{h^FQ1`fCO1fB!{h%E!s6-fD!{h-F!wL<E!wL1E!wL3G!wL<F!wL1F!wL3G!wL9F!wL1G!w6+F!wL-!s<1!wLUHfG!sc'!wL0F!wL%!s,$!u%$!sL'5!zz7H!ur<G!ur1G!ur3H!ur9G!ur1H!u\+G!ur-!s<1!urUIfH!sc'!ur0G!ur%!s,$!u%$!sL'5!z>\JQ1`fGO1fF!z>%I!s6-fH!z>-J!vh<I!vh1I!vh3K!vh9J!vh1K!vR+J!vh-!s<1!vhULfK!sc'!vh0J!vh%!s,$T!s,%!sL%5!yZ0!u6$L!u69K!u61L!tx+K!u6-!s<1!u6UMfL!sc'!u60K!u6%!s,$T!s,%!sL%5!xvZNQ1`fKO1fJ!xv%M!s6-fL!xv%!v+$N!v+9M!v+1O!un+N!v+-!s<1!v+UPfO!sc'!v+0N!v+%!s,$T!s,%!sL%5!x:-!tf$P!tP+O!tf-!s<1!tfUQfP!sc'!tf0O!tf%!s,$T!s,%!sL%5!wjXRQ1`fOO1fN!wj%Q!s6-fP!wj%!u\$R!uF+Q!u\-S!s<+R!u\XTfS!sc'!u\0R!u\%!s,$T!s,%!sL%5!wB+nfT!tK+S!tKXUfT!sc'!tK0S!tK%!s,$T!s,%!sL%5!w#VVQ1`fSO1fR!w#%U!s6-fT!w#%nfV!uA+U!uAXXfWQ1UfV!uA3V!uA%!s,$T!s,%!sL%5!vd&!t3OYfXQ1UfW!t33W!t3%!s,$T!s,%!sL%5!vLTZQ1`fWO1fV!vL%Y!s6-fX!vL%!u%O[fZQ1UfY!u%%Ag00bGS1qf[O1Q1A!so%!s3&g00ceS1rg00e2S1s!t{CUfZO1O8f\f[O!#M5%fKS1tf[Q!#]B%p,1KO2S1u!s/$3Q19g00gUS1vQ1VQ1;!u8%f0O1g00gnS1wQ!#e]$xO3O1S1yQ!sP'f]f1O1Q!s?%!#Vc$i201xpB1120!#4?&!wX,!uH$S!s,%T!s,%Uf[!wXX^Q1`f[O1fZ!wX%]!s6-f\!#XG&f0Q1qf]!vt/^!s3$Q1rQ!vjG]!vj$_f^!{c&tf^Q!vW-Q!v'/`!v'4!u~1!tP'_!tPP^!tP$`f_!tP+_!tP<a!tP>!wN/!tP$S!s,%T!s,%Uf_!wNXbQ1`f_O1!v@%_fa!s6-f`!wN,!ur&a!urPa!ur$cfb!ur+b!ur<d!ur@!tALb!tA$dfc!tA+c!tA<e!tA<!w3/c!w3%!s,$T!s,%Ufc!w3XfQ1`fcO1!v/%_fe!s6-fd!{[/!ucId!uc$ffe!uc+f!uc<h!uc>!sa$g!sa<i!sa:!vD/g!vD%!s,$T!s,%Ufg!vDXjQ1`fgO1ff!vD%i!s6-fh!vD/tfi!u'<l!u'Fj!u'%!s,$T!s,%UfjO1O5f!sN0k!sN%!s,$T!s,%Ufk!uS%!#dU'!#Zz&l!#K&$MQ1h!#e#,2S1z!wl&!sU/S!sU'!#eP7!#K}&!sJ&X!sJ2g00hPS1{g00idS1|Q1U!sQ$1Q!s2$!sT'1S1}!s}0\!#eh&=g00kCS1~!s`+O2O1S20g00ldS21!s>+S2!}=$!s`,Q!s[$!t1+O2S23O1S24Q!s\$!tJ,25O2S26!tO&Yg00nGS27Q!sw%YQ24Q!#6a&!#J-YoQ1`flO1fk!yF%n!s6-fm!#=s$!wi1n!vn%!wW9o!wWFo!wW9Q1{!wA%!sG$1Q!w><!v\%!sL%!w9%8!vV%!s9%S29O2Q!vS,Q27Q!s9$!vN&8!vN1!u94p!u9Fp!u9Cp!u9Hp!u9,:!u9&!s9$S2;!u95;!u9,:!x_^sQ1`fpO1fo!x_%r!s6-fq!x_5Sfr!v/Fs!v/Cs!v/Hs!v/,<!v/&!{o&=!v/5=!v/,<!x@>Tft!tkCt!tkHt!tk,>!tk&!s9$S2?!tk5?!tk,>!wr\wQ1`ftO1fs!wr%v!s6-fu!wr5Tfv!uaCw!uaHw!ua,@!ua&!s9$S2A!ua5A!ua,@!wL3!tE'x!tEHx!tE,B!tE&!s9$S2C!tE5C!tE,B!v~Z{Q1`fxO1fw!v~%z!s6-fy!v~+!u;'z!u;H{!u;,D!u;&!s9$S2E!u;5E!u;,D!z~4!t%4|!t%,F!t%&!s9$S2G!t%5G!t%,F!v<Wp+01@Q1`f|O1f{!v?%~!s6-f}!z?/!tz4~!tz'!tw&!s6&!tt31Q1U!t8$!sE&!u$%!#;o1!sF,!s&$2!sf6A!sfBA!sf,!v#WDQ1`!sm&!t\%3!s?&C!s?4p+01B!v9%!tq1C!tqBD!tq,g00ne!tsC!#}t@!vB$AQ1Yp,1K!sF$O2S2H!s7$2spg010GS2IQ1hQ1D!$6v3!#|%$2JO1S2K!s2%LO1S2MO2S2NO2S2OO2S2P!t4+Q27p,1S!uU%1\p,1S!$6I3E!s+1!$80'!t;&QO1S2R!u{$!s$32Q2NO2O2S2S!t@%g010dS2TQ27!#y$'O2S2U!tM%!#y<,zO2S2V!sf$S2WO2S2X!u'/!#p|'O2S2Y!sd'g!sd0Z!sd&[O2S2\!sd1j!sd,]!sd'!#j^'!#FE$!#73'2S2^O2S2_!sv&`O2S2a!sv/g011@S2!uG+!sx&!s7'Q1PO2S2c!v++d!t[1l!t[,e!t['!s:&!wS32J!v},S2f!w$&S2gO2S2h!tb22SS2i!z9$!t'%j!tf'!s;'Q26O2S2k!sk&lO2S2m!sh/3_S2n!sh-oQ2T!sh$!s;'!#:a&}O2S2p!t]+qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2y!~s%2PQ2y!~>WI!}}&F!}}%E!~>+H!s?4p+01G!~>$!t<&AQ2SQ2x!tEWM!t+&J!t+%I!tE+L!s?4p+01K!tE%!t<%AQ2XQ2w!tEWQ!t+&N!t+%M!tE+P!s?4p+01O!tE%!t<%AQ2\Q2v!tEWU!t+&R!t+%Q!tE+T!s?4p+01S!tE%!t<%AQ2aQ2u!tEWY!t+&V!t+%U!tE+X!s?4p+01W!tE%!t<%AQ2dQ2t!tEW]!t+&Z!t+%Y!tE+\!s?4p+01[!tE%!t<%AQ2hQ2s!tEWa!t+&^!t+%]!tE+`!s?4p+01_!tE%!t<%AQ2mQ2r!tEWe!t+&b!t+%a!tE+d!s?4p+01c!tE%mQ2rg014j!#;2]AO<Q2T!s3$1KO2g016GS2z!$C7E!tp&h!tp&f!tp%eO3S2{p+01g!$CTS!#6b'7!#6X&|!t3&i!t36}Q2{Q1R!t9%1Q1S!s0+T!s0+U!s0&O?S2~!t\$!#BN$W!sH+!$>u8!sE+!$>x5!sB+!$>{0S30!v]%b!wTX2|p,2HH!vp$!t0$!ue$!uc$p+01ag018CS31!#A,2g!#=x$S32O1S33!#:j&]Q32!s>%4Q!s[&:!v_%2S35O1S36!sQ-!s7$7O2S38Q31Q23O1S39!sG&24O2S3:g018hS3;Q1hQ2MO2S3!yO$27Q1hO2S3=!sU'MO2!s?&2NO2!#^>$S3>!s/'?!tF'!s\$@g019PS3Ag019lS3B!t,%f1O3pB0000i212HapB0121S3CQ3@Q3!#F='!t-+pB1!sF$Df1g01:PS3Eg01:jg01;P!t<'O2Q3=eS3FO1S3GQ3>!vg$=Q1=g01<1S3Hg01<QS3Ig01==S3Jg01=iS3K!sI%>RS3L!sW$iO2S3MQ!s?$Q!s:&!$@p%2S3N!s9'dO2S3OO3S3PO3S3Qg01?;S3R!y>$?gS3SQ3IO1O3S3TQ1>!s3$g01@GS3U!tA%@eS3VQ1=f!yw$Wf1Q!s5%3O2S3XO4S3Yg01ACS3ZQ1=!sd$AaS3[g01BES3\!s;'C0S3]g01COS3^Q3^g01CoS3_g01DOS3`Q!sQ&Q3]Q!sG$Q!sB$E3S3a!tX%E^S3bQ1=Q2|O2S3cg01FAS3dg01FhS3!#?e$!#Ed%2S3fO4g01GKS3gO7S3hQ1wQ3^O1Q3[!t:7Q!tQ9Q!tL'GkS3i!w3$!t7%!uv$jQ3cO3S3kg01HNS3l!sD'E!tU+mO4Q3gO7!tM,!t6>Q!t1&jQ3fO3S3nQ3lQ!si+S3oO8O8g01I5!sj,_O2S3pg01IWf0f2Q!z6$JIS3qg01JiS3rO2Q1VQ!s6$KIf0f!zE$rO!vX$L5!vp$7f1O3O4S3si224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|,$5i264__x2!s4$6i274__x3!s4$7!{Q+!}Q$|f!#GD&Zf1!x@$!$V;%Q1Zf!s2$f4!|i-!|o'5!s+$6!s+$7f0p+01m!#M6'f7p+01bO5i287__arith!tt$8i296__sat5!s6$9i2:!s6%4!s6$:!s<';5cstr1!s5$;i2<!s5$0!s5$<i2=4cstr!s4$=!tx$u!#4~%eQ33Q34Q36Q38Q39Q3:Q3<Q3?Q3CQ3DQ!~I1Q!}'&!|~'Q3YQ!|K&!zZZLTS3t!yO0u!yO2v!z=,vO8Q3pQ3s!xP%!xD%!x;%!x3%!x'%!w{3!$QE$0f!{;$wf!#i6%1\f1f2!x'%S3x!wp>,2sp!#S:&:p+01lO2O1S3y!x2%+01aO!wT%8!wT%!w`/!wW%!wN%!wF%OCQ2zQ2~Q30Q2z!$:Y$Q2{!$J\D!#:P&!$J_+!s8+!$B&,!sq$!$Be8!sg4!s8,O7S3z!sj1!$<98!sj4T!sj0{!sj$k!sj'!$7,5!sU'6S3|!sS$m!sS%!sJ$!sF-4S3}!sF$n!sC63S3!#?x$!$+'K2|Q!#A'%!sk+<S4!#s4-!s=&!#ABA5S41O2S42O2S43O2S44O2S45O2S46O2g01M7S47!#@U^Q1dQ1ig01NUS48g01O@S49!s<%O2Q3=g01OXS4:g01P=S4;Q1=Q49Q1]Q2Tg01P\S4<Q1dQ27Q3EQ1=Q27O2S4=!x6$h!s:&1hO2S4>O<!~`H!~W2g01Q>S4?!~7&!~a'!#8n?b!tX,@Q3d!s7&!tU%A!#9a&!~=:Q3=f0!|qN4Q48!v1$i!$Y7&!s%2iO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4H!#Bi$!#];+4O1S4IO1S4JO2S4KQ4:Q!wC1Q4<!w&&4>Q4HQ4J!w3&!sX%L!w3YQ!w-P4A!v{,!tE%M!v{C4K!v{QO@g01Q\S4Ng01RiS4Og01S!yl%=O2S4PQ1dg01Se!#;#$1S!{J'!{j-O6S4Qg01U>S4R!sa%Q27Q27O4S4SO4S4TQ4OQ4PQ1iQ4QQ4SO4!|n$U^S4UQ1Cp!#LI$!#64Fh!#643!s8$p!#JI/VQ!#J?4h!#J?%4VO1S4W!#Il+!s7%XO2S4Y!#JB/gO2S4ZO1S4[!sT-Z!sl%\!xay!|X&D!#C@&4]Q3lQ4]!xfC1Y!vT,!sc'!xxCS4^!x{/S4_Q4WQ4YQ4[Q!uV=p-0Q!#>}6VQ1=f!u%$`!#?/Ag01W3S4a!#?KSQ!#3t%j!v+&g01WWS4b!sX7f3O6S4c!#FqJ4@Q3l!t$,S4d!#@/Bi2>4__p!#EJ$!v4'1A!#OY$f0O2!#E2&27!v5%e!#?~3>f0Q2W!{^+fNO3!wxA!wu/!wrC;!#5E&7O1S4fO2S4gQ!#QT'4f!#QT+IQ1h!s7$S4h!#Q_'4i!s/'j!#Pz%!#QJ$4f!#QJ+!#QD%4k!#QD/!sk,!#QD%4lQ3GQ4if4Q3FO1S4m!y],!s%%!#O]+Q3U!s7$!s+%Xf2!|M'O4f!|Y+O4S4n!#F+B!yv:!yD:5O6S4o!}RB!#F\%g01X;S4pQ!#7I%!#4L$4O2S4qO3S4rO3Q3lg01X^S4s!sL&11Q2LO1O3S4t!y{&O7S4u!#Ow^Q3fg01YAS4vQ4r!#OIP!#Hx&!u=&]Q3fO3O3S4wQ3lQ!u,,8O3S4x!{}+yO8!#I0N!|'1!s%%Af3!#I>&!#oB$f!#zP$!#nL%4z!#\P$f!$7#%f3O2S4{O!s['!s=%!#5:$f!$t]$!z00!#Iq7!|},U!#^%+!#9N-2!#wz%!}A'QfrO6!}C%i2?!#Ne$7!s6$?!}S5i2@!sH%!sX%@!sN-!}iPG!{~4HQ3IQ3J!#YX/4BO2S4|Q3QO3Q3RO2Q!#Y6+4}!|W9!s+%Wf3!|]-!s2/!sU8X!sU;S4~!s5/O4!#PH^Q3cQ3d!#WY,5O1O2S50!{64!~FP!tA@50Q!#Xt+5O2S51!t<'4o!tAE!#Y3E51Q3c!~f$!#9K+!s}+4dO8!|VWS52!y50!#Wi$2O2S5!$%C%f3!s5%4f4!#Wn'3!#]A$55!#S5&27!|b$56!|B2!|H>S57f0Q2O!#X4'p+01nf8fVp+01cO!|%%!#:VGS58!{nB4gQ4jQ4kQ!#9/&Q!#9$FWf1Q4~!zJE!#8f:!#8KB!yC$4IO2S59Q3lQ!#7m,!yFauQ3lQ59!#7eP!s[$!#7>'!ycY:!#7>6f!#7/&Q3x!#6p&f3!#6cMS5;f0Q2H!#Yb320O2O1p+021fYp+01e!#6`&!s+$?!yS:!#6L;S5<!y_B!uR,!s%-!#6R8EO2S5=!s:1DO2S5>!s:1CO2S5?!s:'MQ3NO3S5@O3O3S5AO3S5B!#7:%!t51!t&+4|Q3OO3S5C!#7d45DO3!#7f8VQ1=f4O2S5Ef2!sA67O2S5Ff7!#7J,5Gf5!#7J-!#82'!s:&f3!sh06O2S5H!sh/O4S5IO4S5J!#IFDYhS5K!{bV!#?l$!#iH,2RO2S5L!#7B&2Q4I!#8]$MO3S5NQ5M!#6S1S5O!#@xP!#C7'FO2S5PO3S5QO3S5R!}=$N!#Bz+5S!~6acQ3dQ5!#T`&S5T!#CqaQ4vQ5Q!#;\I!v1GmQ4qO3S5U!up$L!tw+V!#;FfL!#;F+!#g#'5W!t$+!yDW!#Eq$!#o2+!#=y@U!y=2X!#5}$S5Y!#<kRi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%Ci2D4__x!#6`$!#4-8g01ZLS5Z!#6Z$Q1Zf5!}2%[f6O2f0!#iH'!#GC&4O2O2Q5[O2O2S5\!#>3%!~O$]!#GP%3!sQ&!sn$^!#GP'!t#&_f8O2S5`!#>M%9!#>M%a!sD%bQ!tZ'f5!#H$-6O2O2!%@~,7f8O2f5O2S5c!#8W3!#?+HA!s+$B!s+$C!s+$Df0!#?8'!#Hf,!#kU%!#[>/n!#Hn06f7fnp+01ap+01bO<!#9@,!#^,<@i2E1A!s3$EQ2zQ3zQ46Q!#fad4B!#c'&dQ4B!#S`'!#bK%!$??$5dO2S5e!#bH9dQ27Q4=Q4BQ5d!#bH%!sX%f!#bH~!#bH'!#fE,!tE%g!|t+!#\`95e!#fEW4BQ!#ee&5d!#c\$5h!v39!v&%5f!#eU%!#eJ~!#eJ+5gQ3dQ!#e?D5h!#e?RQ4NQ!#d7'4B!#d7+Q!#d2-!#rM<h!#rM3!#d$5R!#PrF!#hddlQ!#lVD1Y!u;$h!#bgD!vH/S5i!#bd]!#bZC!#Iu;dQ!#ac/!#a6D!#Gl&j!#a1+!#Mr$!#a1&!#a#6S5kf0Q2[!xV+fJ!#a&m!#MOG!#F}1!$14%g01ZfS5l!s1%[O!sT$hO2S5mQ3NO3Q3OO3!#F05n!wA,!#_xDu!#A8e4q!#M?P!#D+4!#]~$5o!#MX/S5p!#]pc!#]P+f3!#]E,4{!#MTOqf0Q2Y!#]<4S!#]<,!yS'Mfn!#MZ`Q58Q!#M]g!#LN'!#MG'!yb$Q5mQ5?O3Q!#M9$!yW'5DO3S5r!yR+!#K%CQ!#H[D!#H-hP!x~+s!t?D!#GNC!#Fna!za%!#Fn+!#FA+t!#\-WA!#F1$!#F%$!#Ey=Q5\Q!#E2+f6O3Q5`Q!#DX05^!#DL%!#D<nS5u!#D?GS!#D?,g!#D?,j!#D?T!s-$!#D:${Q45!#D:fC!#D:,C!#D:+OO2S5v!#D,BCQ1O!$'\&!sX$w!#D,~!#D,6!tE%x!#A6Cv!#D,XC!#D,'1O!#D,%y!#D,9!v&$5w!#D,~!#D,4x!#D,Iy!#D,`C!#D,9!$6h<h!$6h3!#D,5NQ!#AuHQ5jQ!#?q$`!tB+fF!#?q~!#?q5!#>{,!#]h-!#]6&2Q3X!#xD0!#fYy!#[A$!#fNM!#8j,!#>uXQ!#=|$]!$Rv+!xY/!#=|&!w^'Ifj!#=|~!#=|>!#=:,!#s#5VQ1=!#Ui$zf4!#bY-{!#c''5G!#b10f1Q5I!x8E!#;u9!#`zT51!#?\$!#`i/!#?1~!#?1+1!#F#2!#=Mm!#;o1X!#;o9T!#;o,j!#;o,f!#;o_|Q44!#;ofE!#;o,E!#Y'/FO1S5|O2S5}!#;wBEQ5|!#X~&!sX$~!#X~~!#X~7|O2S60!#9$C}!#;wXE!#X~+|!#;w$61!#;w9!v&$5~!#;w~!#;w360!#;wH61!#;w`E!$>7/\8!#;y+!$Jw9h!$ci$!#;b+J!$KS$!s\DO6e!#<1Pg!st+f>!#<1O2ee!#<5_!#XLlc!#6VI!$I0%fO2O3S62!#;~;!yH@2!#zZ1!#Y^F!#Y['f1!#j>'2fO2S63!#zN&!$Tw%!s=$!$9;2!$;v,e!wt,A!wt0!#<ET1!$zz/g01]OS64O2S65!tO$eQ58!#[[$!zH$!s7$<!s\%!s7$Q37O2S66!sS&!#=6O!#T-'5A!#yg8>Q!#yY5O3S67!#BTB!#=O${!#y54X!#=O[!ytG!$bv-2Q2QO1S68O2S69Q5MO3S6:!#xL4!z$G6:!#>7~!#>7/!u?%fQ3mO3S6;!tL$!$'_4!t$W!v;$69!#vS+f!#?D3!w@V!v?%!sr,!sSA;!wA0!#W2$!#@^\Q!#EA2!#ui,3f!|T$<f4!#ui+63Q6<!$>#$TQ2|f5!~Q+!sT&=!s9+Zf6!$ec$4O2!#W[+4!~x$!sK'5_!#vX$!#W\X!#B\-!#BR'l!#B@+!#B>,9!#3i,!#8Y<!tt%65!#3/%!s3$6!%/q,O2eO>!sR$!#Bb$}Q43!#BbfG!#Bb,G!#Bb/5O1S6>O2S6?!#BbBGQ6>!#Bb%!sX%@!#Bb~!#Bb6!tE%!#nQC6?!#BbXG!#Bb'6>!#Bb%B!#Bb9!v&$6@!#Bb~!#Bb4A!#BbIB!#Bb`G!#Bb/^]Q1{Q1}!s+$aQ1C!%#J%j!%#J%!#B_&O3!%5v-!$Z96f0O2S6C!#X'$!s3%DO7i2F1!$zO$Fg01_;!%F@'!#C-&1S6E!tK+!tH%!t7=6CQ6DO!#40$Fp+01FQ1}f\O6!se,i!se>2p!#Yq&}O2S6FO7!#ZU+j!s^A6!t=$!%#s$f0!$\H5i!$\H%6GO1S6HQ!$[r'6G!s>%I!$\E/hO2S6JO1S6K!sQ-J!sQ%LQ!$Z30Q6HQ6IQ6KQ6L!#FHDq!u@,f:!#FIO!t5A!#[TC!$[T3!$Br,!#VU'6M!#F]Z!$Tb84O6!#<dAu!|f$!#F_54y!#;=M!#^4-Af2Q2TQ3w!#F42!$0I,2!$QK4!#:%0>f0Q2oQ2p!wu-=!$s~/!#FJT!y>H2Q!$I>6of9fWp+01d!$I>N!yIYQ5:Q!$DO;1!$DO&2fZp+01f!#^ua!tpA1!#^l3!#H%95E!$\u1!$A~9!sS%H!#HF-f6!#HR-!#HM~!#HM$!$Ap+E!$Ap&6NO3S6OQ6N!#HJO!$K$$6O!#HJK!stAcQ3dQ6N!#Fs3Y!#_7bQ!x55!#E`-4f5O2S6P!s,%Q!#Ec&3wQ6P!#Ec,6!~$+!sW$!s6+Zf7!#E`$5!#E`0!~L-5O2!sW-\f6f7O2S6R!#Eu^!s+$C!#aY/!%$B,mO2O1S6!#vD$!#3L07f8p+01bp+01cO:!|L-!#aQ=i2G2Zi!s4$GQ6E!#<C$m!#>O+!%>s&g!#>O$fO3S6!&0/'!#:p$1O4e!sg$!#F\$~Q42!#F\fF!#F\,F!#F\-2JO1S6UO2S6V!#F\BFQ6U!#F\&!sX$W!#F\~!#F\7!tE$X!#CeCV!#F\XF!#F\+U!#F\%Y!#F\9!v&$6W!#F\~!#F\4X!#F\IY!#F\`F!#w98!%Ut+!#Cb24X!v>$O!$5J$_W!&0=$1`7!#C^-Q27O4i2H1ipB012Hp!#br/BQ!$v3H!#C%+l!t_,!#C%Q!#wWd!s%%!$gJ@!#;8&!#:c,S6Z!#:r/!#;S6!sd0z!sd1[!sd05!#<,15Q3X!#;cH!#DLP7O6S6\!#dFJ!s/%!#<%$6O2Q50O3S6]O3S6^Q!$`|m!$y^%!$X:$KO2S6_!t#&S6`!#]Sh6_O3Q4vQ6!$~s&S6a!#Fw/!#<aa!yj71Af5!#;F%0Q6=!$r+'Q56!%OV%6=Q5_!$;\'3!#<0-4!$q{:!#;nH>f0Q2jQ25Q!&$H'!#|r%1Q!%iU3!s>%!%m#$!}>+=f^f!#[/0!#}9~!#}91!s%%!$bt8FO2S6bQ5B!#g/'!sM16b!#gK8!~?EFf9!}J-4!~<0!sU0VQ1=f9O2!sV0!s2-!$sC:!s^$8!s^=!#G]'5zf9Q5H!#GF_!$#>B!}z%!$#$o!}dE!}+-!$\b&!#~zfi2I4__x8!s4$Ii2J4__x9!s4$JQ!yx>!#G<08O2S6c!wg$!$\a-6RO2Q6c!#G@,!&-1&7!$[R$!%ZZ$\!sh%Q1\f9f:O2!~6%6R!s;%YQ5a!$>Z$!#GW&6!~M/7O2O2!sP'1\f8!yu$6!#GTA!#G`O!s+$D!s+$I!s+$J!#Gr$!#3'11nO1O1!#g+1!%ug3n!#3856f7fZf^p!#gM+?!#3D,!#H:=Q1nQ!#Gc43!#Gc,40Q41Q2zQ1qQ2{O!&Fu+!s4$S6!%p{$!&>[B2|!%F#,8!%Fn$O3S6e!sd$tQ2{!&;|'S6f!&<#1!#a?9f1O4!&<<5S6gO2S6hO2S6iO2g01aWg01bo!sb$Q2{fyg01dIp!#_+&h!#Au'eg01eZ!t2&!tS$AQ1Y!t;$g01fiS6jQ18!#b0$k!#Fa%kQ6!$bz$of1!#XDG!#6h@!$Kv'4|Q3P!$RB,!sM2!$rR-!$Ri6O3S6l!#w@A6Z!#V=76[!#A4]!#5N@9Q!$jPL3mQ3d!#?,%69Q5LO3S6m!#A,L!%]2_Q6mQ!%%b7!#AAWk!#w`8!va;o!v7M3n!$V?$!v4'S6n!#vEp1AQ54Q2Tf2Q6=O2O2S6oQ53Q!#uI$!s6$p!s3$!$lL$6q!$\g%6Pf6!|0$f6Q6Q!s_%r!#6BXf0!#Vm/n!#_|%1oQ!}E%8O2!#W?'f7f9p+01cp+01d!#Az/!#O#B2i2K2Hx!u}$K!s+$0!#QCG!#cL9mf7fUp+01b!%,dO6s!tCB!#cOU1o!#cO&0fX!v7%!%$x`6tO8O5Q2zQ6dQ6ig01gS!#8c%3HQ4PQ!%MM&p+01f!tY0e!#[s$uO4Q3SQ4PO1S6vO3S6wp!#7E%p+01Yfug01i4Q!s=&p!#7M3jH!sB'O2Q6sQ6tg01k!#e}$Q6uQ6v!s1+!%a}I!$4l>!}E@j!#cM1!},?!v5$Yf0f0O2!{\%!%eF%O1!wX-!#T%B!%dGL!uK3!#oZ-!#eED3u!uKH!#3R$!#37&YQ3wQ3w!uV'!~4%f0!#@`&O2!u_MO7O9!#X\$lnS6x!ys6gQ37O4Q6vO3f!%wN$n<!}=%!#`s+!%U63p,2HL!#=DB!#Pd5!#<?C!#VH2!#<8$f!sU95!#<n$!%?_O!#K69!#<zV!#k^'68!#k^$y!#=2Zy!$5|,RO1!$<z$z!#:1'g01o\!sr7O5!#=\~!#=\$z!#=\sy!sr3!wZ:6nQ6\!$4Cb!s+$!#X/65ZQ6og020@S6{O2Q53Q6pQ6q!s?$rf9!#lX_>f0Q5Z!#F{%,1Sf7!#=`$7!&?i%g020]S6|O!#yP$!sQ'!%%D+!sV+2V!sH2g!sH4Z!sH2j!sH4_!sH12!t45c!sj2l!sH365!sj2!#MP'!sk,k!sI$6{O2!s$/Q!#o>%f7!#?J+6!#o<TQ!#4l3!#L^&4!#5+2,1SQ6|!s>4!&B[/!sC5g!sC?!$`T&2^!sC5!&A<-!s`5!&@v&64!s`6!&@6-!#7&$!s$1f1O2eQ6xg02!tn$!%eF<!sP$O:!#BZ-O8Q2zQ6eQ6hQ19Q1vQ6x!#PsJhO1O8Q6kO2O1g0239p!#jD&jp+01k!#PW+f1fsf1f0O2O6!#D$/6ee!tN$fQ6gg024d!sW$!w{&!&3|1fmO6!#Qi$g02!$;z%p!#Qg0f1fn!t6&5!u\04!#\W%40efk!s4'!s:&2~ep+01\!s3$!&94O2}!#B#%gO<ei2L3HFK!zG$Li2M3HIN!tL$Mi2N4HOUT!s4$N!tn%n20010!s#$12!s/&i2O1H!sK$Oi2P5Hstrm!s5$P!sZ+1!sZ3!sU'Q3HP!#4v$Q!sSER3HHD!s3$R!sSES3HPV!s3$S!sSET2HW!s2$T!sREU2HS!s2$U!sREV3Hsp!s3$V!sS?2!sS$W3Hol!sS$Wi2X3Hao!s3$X!w@=!t5'Y4Eout!s4$Y!sTEZ3Ein!s3$Z!u8E[2Lh!s2$[!sRE\2L!uc%\!sRE]2Lw!s2$]!v7E^2H!#b,$^i2_3HGR!s3$_i2`2MF!s2$`!t?Ea3HAG!s3$a!sSEb3HR!z$%b!sSEc3HR!tn%c!sSC!wcEd2Z!xe%d!sRC!s+$G!sxEe2Zs!s2$e!sREf2C!x\%f!umEg2C!x\%g!sREh2C!x\%h!x\Ei3HRL!s3$ii2j3Ha!%n3$ji2k3Ha!sy%ki2l3HS!&4U$li2m2H!y'%m!uZEn2H!#3x$!#6q%n21!sR<o2b!vZ%!wZ%Fi2p1X!s1$pi2q1!#5=$qi2r2m!tt%ro").
Qed.

Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Abbreviation BRm := (BR s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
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
Proof using HH. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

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
Proof using HH. di_scalarD BR_st_last_flushD. Qed.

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

Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.


Definition str_res_pcC (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrAU.f_deflate + 0x21b8)) : word) | inr _ => pc_epiA end.

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis HK96 : FR + 112 + 4096 <= K.
Hypothesis HROMI : forall m, ROM m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m.
Hypothesis CRCZF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkZF6a.crc32_z_run6aF.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflApiF6a.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflApiF6a.gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.gzx_shA mem RNG G E N C gzh.
Hypothesis HGd : ds_gzhead ds = G.
Local Abbreviation HEAP := (AHEAPa L RNG st LB).
Local Abbreviation CREG := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.CREG S p sp).
Local Abbreviation CREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.CREGS S p sp).

Lemma heap_frameN : forall m M, HEAP m -> agree_out [(SP, DEFL_FR6a)] m M -> (forall x, m x <> None -> M x <> None) ->
  HEAP M.
Proof using HATOP HFRAME HK96 HLIVE HWF.
  intros m M HHP Hag Hgr.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  assert (HagO : agree_out (ZRFo K S sp p zp ds (OLEN0 + AV0)) m M).
  { eapply agree_out_weaken; [exact Hag|]. unfold ZRFo, DEFL_FR6a in *. cbn [in_franges]. intros x Hx. lia. }
  apply (HFRAME L RNG st LB m M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Y.lz_ivlsA (ZRFo K S sp p zp ds (OLEN0 + AV0))) HHP).
  - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Y.munch_of_agreeA _ _ _ HagO).
  - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow s6a_segs m M Hgr).
  - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Y.forall_ivlsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096))).
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Y.lz_client_rngA CI LB K S sp p zp ds (OLEN0 + AV0)); [exact HATOP | lia | lia | exact HLIVE].
Qed.

Local Ltac hstep HHP HDI HDI' H' :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                _ _ _ _ _ HHP HDI HDI') as H'.

Local Ltac creg_in := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.creg_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cregs_of; cbn [In app];
  repeat (first [left; reflexivity | right]).
Local Ltac cregs_in := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cregs_of; cbn [In]; repeat (first [left; reflexivity | right]).

Definition FCC (m : word -> option byte) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m.

Lemma FCC_keep : forall m M,
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v) ->
  FCC m -> FCC M.
Proof using rc.
  intros m M Hk H176. unfold FCC, SPLD176 in *.
  apply Hk; [unfold DEFL_FR6a; lia | unfold DEFL_FR6a; cbn; lia | assumption].
Qed.

Definition CPRE (r : word) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = r /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m.
Definition COUT (r : word) (regs R : bvmap 5 word) (M : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = r /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M.

Theorem ifp_comLA : forall r : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok r ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflIfpA.ifp_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB
    ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) r (CPRE r) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.FP_CLOB6a (COUT r).
Proof using AMEMCPY HATOP HF HFRAME HK96 HL HLIVE TFBITS.
  intros r Hret. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflIfpA.ifp_stmtA.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL HHP P2 (P10 & P1 & H176) Hpre.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.call_fpA ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HK96 TFBITS AMEMCPY HF
              (zrh_O _ _ _ _ _ _ _ HL)
              regs m1 m Y r HDI HAF P10 P2 P1 Hret Hpre)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & B2 & B1 & Hfr2).
  assert (HagG : agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GD S p zp ds sp K FR) m M2) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.di_agreeD; eassumption).
  assert (HFo : forall x, in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GD S p zp ds sp K FR) x -> ~ (SP <= x < sp))
    by (intros x Hx; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.gd_frameD; eassumption).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA m M2 _ regs0 HagG HFo HFR HSPL)
    as (HFR2 & HSPL2).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                m1 m M2 Y _ HHP HDI HDI2) as HHP2.
  assert (CELLS : SPLD176 S sp M2).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
    unfold DEFL_FR6a, HIGHMEM_LO in *. unfold SPLD176, DEFL_FR6a in *.
    eapply cell_agree_out; [exact HagG | intros x Hx Hin; apply (HFo x Hin); cbn in Hx; lia | lia | lia
                           | exact H176]. }
  exists R2, M2, m1.
  split; [exact Hms2|]. split; [apply agree_out_refl|]. split; [exact HDI2|]. split; [exact HAF2|].
  split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|]. split; [exact Hfr2|].
  split; [exact B1 | exact CELLS].
Qed.

Lemma FCC_agree : forall m M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A)] m M -> FCC m -> FCC M.
Proof using HATOP HH HK96.
  intros m M Hag. apply FCC_keep. intros a w v Ha Hw Hc.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  apply (cell_agree_out s6a_segs _ m M a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. cbn [in_franges] in Hin. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A in Hin. lia.
Qed.

Lemma CREGS_keep : forall (R R' : bvmap 5 word) (Lw : list reg), CREGS R ->
  (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r Lw = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r) ->
  forallb (fun rv : reg * Z => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in (fst rv) Lw)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cregs_of S p sp) = true -> CREGS R'.
Proof using .
  intros R R' Lw H Hfr Hb r v Hin. rewrite forallb_forall in Hb. specialize (Hb (r, v) Hin). cbn [fst] in Hb.
  apply negb_true_iff in Hb. rewrite (Hfr r Hb). exact (H r v Hin).
Qed.

Lemma cm_hfA : forall regs (regs0 : bvmap 5 word) m1 m Y beg,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> FCC m -> HEAP m -> CREG beg regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds Y beg -> PBL < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1fc8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x208c)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1' /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.hcrc_update gzh Y beg))
    /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ FCC M /\ HEAP M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.hcrc_update gzh Y beg) beg
    /\ CREGS R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using AMEMCPY CRCZF HATOP HF HFRAME HGA HGS HGX HK96 HL HLIVE HROMI HWF TFBITS.
  intros regs regs0 m1 m Y beg HDI HAF HFR HSPL HFC HHP HN EG HSI HPL Eq.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (HFC : SPLD176 S sp m) as H176.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.CREG_S S p sp beg regs HN) as HNS.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_7.cm_hdA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs m1 m Y beg
              HDI HAF HSPL H176 HN EG ltac:(lia) ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & _ & Hcr & Hfl & Hfr1).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_7.cm_hd_pc in Hms1. rewrite (proj2 (Z.eqb_eq _ _) Eq) in Hms1.
  assert (KS1 : CREGS R1) by (apply (CREGS_keep regs R1 _ HNS Hfr1); reflexivity).
  destruct (Bool.bool_dec (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y)) true) as [Ec|Ec].
  -
    destruct (Hcr Eq Ec) as (A1 & A10 & A11 & A12).
    rewrite Ec in Hms1.
    pose proof Ec as Ec2. apply andb_prop in Ec2 as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_4.call_crczN ROM mem S p zp ds flush ra sp RNG K HA HF HROMI ltac:(lia) CRCZF R1 m1 m Y beg
                ((waddr! (AddrAU.f_deflate + 0x2074)) : word) HDI HAF ltac:(apply ret_ok_even; reflexivity) A1
                (KS1 2%bv SP ltac:(cregs_in)) A10 A11 A12 ltac:(lia) ltac:(lia) Had Hby)
      as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B10 & B2 & Hfr2 & Rcr).
    hstep HHP HDI HDI2 HHP2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA m M2 _ regs0 Hag2
                ltac:(intros x Hx; cbn [in_franges] in Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A in Hx; lia) HFR HSPL)
      as (HFR2 & HSPL2).
    pose proof (FCC_agree m M2 Hag2 HFC : SPLD176 S sp M2) as H1762.
    assert (KS2 : CREGS R2) by (apply (CREGS_keep R1 R2 _ KS1 Hfr2); reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_crA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 Y _ HDI2 HAF2 HFR2 HSPL2 H1762
                B2 B10 (KS2 18%bv (strm + 96) ltac:(cregs_in))
                (KS2 9%bv ((strm + 96) / 2 ^ 3 + 2147450880) ltac:(cregs_in)) ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & H1763 & C10 & C1 & Hfr3).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.crc_pending_eqN in HDI3.
    hstep HHP2 HDI2 HDI3 HHP3.
    assert (SIc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds (crc_pending Y beg) beg)
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.crc_pending_eqN; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_adler; [exact HSI | lia]).
    pose proof SIc as (HYc & Hbc & Hpc & _).
    assert (KS3 : CREGS R3) by (apply (CREGS_keep R2 R3 _ KS2 Hfr3); reflexivity).
    destruct (ifp_comLA ((waddr! (AddrAU.f_deflate + 0x208c)) : word) ltac:(apply ret_ok_even; reflexivity)
                R3 regs0 m1 M3 (crc_pending Y beg) HDI3 HAF3 HFR3 HSPL3 HHP3 (KS3 2%bv SP ltac:(cregs_in))
                (conj C10 (conj C1 H1763))
                (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_S.fp_preA_HI ds rc _ HYc ltac:(lia) HPL))
      as (R4 & M4 & m1' & Hms4 & Hag4 & HDI4 & HAF4 & HFR4 & HSPL4 & HHP4 & Hfr4 & (O1 & O176)).
    exists R4, M4, m1'.
    unfold hcrc_update. rewrite Ec.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3 | exact Hms4]|].
    split; [exact Hag4|]. split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|]. split; [exact HSPL4|].
    split; [exact O176|]. split; [exact HHP4|]. split; [exact SIc|].
    split; [apply (CREGS_keep R3 R4 _ KS3 Hfr4); reflexivity|].
    split; [rewrite (Hfr4 3%bv), (Hfr3 3%bv), (Hfr2 3%bv), (Hfr1 3%bv) by reflexivity; reflexivity|].
    rewrite (Hfr4 4%bv), (Hfr3 4%bv), (Hfr2 4%bv), (Hfr1 4%bv) by reflexivity; reflexivity.
  -
    apply Bool.not_true_is_false in Ec.
    destruct (Hfl Eq Ec) as (A1 & A10).
    rewrite Ec in Hms1.
    destruct (ifp_comLA ((waddr! (AddrAU.f_deflate + 0x208c)) : word) ltac:(apply ret_ok_even; reflexivity)
                R1 regs0 m1 m Y HDI HAF HFR HSPL HHP (KS1 2%bv SP ltac:(cregs_in))
                (conj A10 (conj A1 H176))
                (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_S.fp_preA_HI ds rc _ HY ltac:(lia) HPL))
      as (R4 & M4 & m1' & Hms4 & Hag4 & HDI4 & HAF4 & HFR4 & HSPL4 & HHP4 & Hfr4 & (O1 & O176)).
    exists R4, M4, m1'.
    unfold hcrc_update. rewrite Ec.
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms4]|].
    split; [exact Hag4|]. split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|]. split; [exact HSPL4|].
    split; [exact O176|]. split; [exact HHP4|]. split; [exact HSI|].
    split; [apply (CREGS_keep R1 R4 _ KS1 Hfr4); reflexivity|].
    split; [rewrite (Hfr4 3%bv), (Hfr1 3%bv) by reflexivity; reflexivity|].
    rewrite (Hfr4 4%bv), (Hfr1 4%bv) by reflexivity; reflexivity.
Qed.

Lemma cm_loopA : forall n regs (regs0 : bvmap 5 word) m1 m Y beg l,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> FCC m -> HEAP m -> CREG beg regs ->
  ds_gzhead Y = G -> gzh_comment gzh = Some l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds Y beg -> PBL < 2 ^ 31 ->
  0 <= ds_gzindex Y <= Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.nul_lenA l) ->
  Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.nul_lenA l) - ds_gzindex Y < Z.of_nat n ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_deflate + 0x1fc8)) : word) m s6a_rom)
            (mkst R (str_res_pcC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm n gzh l Y beg)) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm n gzh l Y beg))
    /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm n gzh l Y beg with
       | inl (s1, beg1) => FCC M /\ CREG beg1 R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => getr R 10 = zw 0 /\ getr R 2 = zw SP
       end.
Proof using AMEMCPY CRCZF HATOP HF HFRAME HGA HGS HGX HK96 HL HLIVE HROMI HWF TFBITS.
  induction n as [|n IH]; intros regs regs0 m1 m Y beg l HDI HAF HFR HSPL HFC HHP HN EG EC HSI HPL Hgz Hfu.
  { cbn [Z.of_nat] in Hfu. lia. }
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (CP : forall regs' m1' m' Y' beg', DI m1' m' Y' -> AF m' -> FRMSD sp m' regs0 -> SPLD S p flush sp m' ->
                 FCC m' -> HEAP m' -> CREG beg' regs' -> ds_gzhead Y' = G -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds Y' beg' ->
                 ds_pending Y' < PBL -> 0 <= ds_gzindex Y' <= Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.nul_lenA l) ->
                 Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.nul_lenA l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 exists R M m1'',
                   mstepsF s6a_segs RNG (mkst regs' ((waddr! (AddrAU.f_deflate + 0x20a8)) : word) m' s6a_rom)
                           (mkst R (str_res_pcC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN gzh n l Y' beg')) M s6a_rom)
                   /\ agree_out [(SP, DEFL_FR6a)] m1' m1''
                   /\ DI m1'' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN gzh n l Y' beg'))
                   /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
                   /\ getr R 3 = getr regs' 3 /\ getr R 4 = getr regs' 4
                   /\ match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN gzh n l Y' beg' with
                      | inl (s1, beg1) => FCC M /\ CREG beg1 R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds s1 beg1 /\ ds_gzhead s1 = G
                      | inr _ => getr R 10 = zw 0 /\ getr R 2 = zw SP
                      end).
  { intros regs' m1' m' Y' beg' HDI' HAF' HFR' HSPL' HFC' HHP' HN' EG' HSI' Hlt Hgz' Hfu'.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    pose proof (HFC' : SPLD176 S sp m') as H176'.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_8.cm_cpA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs' regs0 m1' m'
                Y' beg' l HDI' HAF' HFR' HSPL' H176' HN' EG' EC Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HAF1 & HFR1 & HSPL1 & H1761 & HN1 & K31 & K41).
    hstep HHP' HDI' HDI1 HHP1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.gzi_put_gziN Y' (ds_gzindex Y' + 1) (buf_get l (ds_gzindex Y'))) as (EG2 & Gz2 & Pp2).
    assert (SI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds (put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) beg')
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_copy; [exact HSI' | lia]).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_8.cm_cp_pc in Hms1.
    destruct (Z.eq_dec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN_t gzh n l Y' beg' Z0). rewrite (proj2 (Z.eqb_eq _ _) Z0) in Hms1.
      exists R1, M1, m1'. cbn [str_res_pcC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA].
      split; [exact Hms1|]. split; [apply agree_out_refl|]. split; [exact HDI1|]. split; [exact HAF1|].
      split; [exact HFR1|]. split; [exact HSPL1|]. split; [exact HHP1|]. split; [exact K31|]. split; [exact K41|].
      split; [exact H1761|]. split; [exact HN1|]. split; [exact SI2|]. rewrite EG2. exact EG'.
    - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN_f gzh n l Y' beg' Z0). rewrite (proj2 (Z.eqb_neq _ _) Z0) in Hms1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.buf_nz_ltN l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 regs0 m1' M1 _ beg' l HDI1 HAF1 HFR1 HSPL1 (H1761 : FCC M1) HHP1 HN1
                  ltac:(rewrite EG2; exact EG') EC SI2 HPL ltac:(rewrite Gz2; lia) ltac:(rewrite Gz2; lia))
        as (R2 & M2 & m1'' & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
      exists R2, M2, m1''.
      split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag2|]. split; [exact HDI2|].
      split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
      split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|]. exact Hpost. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (Z.eq_dec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: {
       rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_loopm_roomN gzh n l Y beg Ne).
       pose proof (HFC : SPLD176 S sp m) as H176.
       destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_7.cm_hdA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs m1 m Y beg
                   HDI HAF HSPL H176 HN EG ltac:(lia) ltac:(lia) ltac:(lia) Had)
         as (R1 & Hms1 & Hne & _ & _ & Hfr1).
       unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_7.cm_hd_pc in Hms1. rewrite (proj2 (Z.eqb_neq _ _) Ne) in Hms1.
       destruct (CP R1 m1 m Y beg HDI HAF HFR HSPL HFC HHP (Hne Ne) EG HSI ltac:(lia) Hgz Hfu)
         as (R2 & M2 & m1' & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
       exists R2, M2, m1'.
       split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag2|]. split; [exact HDI2|].
       split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
       split; [rewrite K32; exact (Hfr1 3%bv eq_refl)|]. split; [rewrite K42; exact (Hfr1 4%bv eq_refl)|].
       exact Hpost. }
  destruct (cm_hfA regs regs0 m1 m Y beg HDI HAF HFR HSPL HFC HHP HN EG HSI HPL Eq)
    as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & HSPL1 & HFC1 & HHP1 & SIu & KS1 & K31 & K41).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.hcrc_update_keepsN gzh Y beg) as (EGu & Gzu).
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.fp_counts (hcrc_update gzh Y beg) HYu ltac:(lia)) as (Fp & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.fp_keeps (hcrc_update gzh Y beg) HYu) as (_ & _ & Kg & Kz).
  pose proof (HFC1 : SPLD176 S sp M1) as H1761.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_pfA ROM mem S p zp ds flush ra sp RNG K HA HF R1 regs0 m1a M1
              (flush_pending (hcrc_update gzh Y beg)) HDI1 HAF1 HFR1 HSPL1 H1761 KS1 ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & HFR2 & HSPL2 & H1762 & Hz & Hnz & K32 & K42).
  hstep HHP1 HDI1 HDI2 HHP2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_pf_pc in Hms2.
  destruct (Z.eq_dec (ds_pending (flush_pending (hcrc_update gzh Y beg))) 0) as [Z0|Z0].
  -
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_loopm_fl0N gzh n l Y beg Eq Z0).
    rewrite (proj2 (Z.eqb_eq _ _) Z0) in Hms2, HDI2, Hz.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_flush0 ds _ beg SIu HPL Z0) as SIx.
    destruct (CP R2 m1a M2 (flush_pending (hcrc_update gzh Y beg)) 0 HDI2 HAF2 HFR2 HSPL2 (H1762 : FCC M2) HHP2
                (Hz eq_refl) ltac:(rewrite Kg, EGu; exact EG) SIx ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz)
                ltac:(rewrite Kz, Gzu; lia))
      as (R3 & M3 & m1b & Hms3 & Hag3 & HDI3 & HAF3 & HFR3 & HSPL3 & HHP3 & K33 & K43 & Hpost).
    exists R3, M3, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [eapply agree_out_trans; [exact Hag1 | exact Hag3]|]. split; [exact HDI3|].
    split; [exact HAF3|]. split; [exact HFR3|]. split; [exact HSPL3|]. split; [exact HHP3|].
    split; [rewrite K33, K32; exact K31|]. split; [rewrite K43, K42; exact K41|]. exact Hpost.
  -
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_loopm_flNN gzh n l Y beg Eq Z0).
    rewrite (proj2 (Z.eqb_neq _ _) Z0) in Hms2, HDI2, Hnz.
    exists R2, M2, m1a. cbn [str_res_pcC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag1|]. split; [exact HDI2|].
    split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
    split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|]. exact (Hnz eq_refl).
Qed.

Lemma gzx_com_noneN : forall X, gzh_comment gzh = None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment gzh X = (set_status X HCRC_STATE, false).
Proof using . intros X H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment. rewrite H. reflexivity. Qed.
Lemma gzx_com_someN : forall X l, gzh_comment gzh = Some l ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment gzh X =
  match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm (Datatypes.S (length l)) gzh l X (ds_pending X) with
  | inl (s1, beg1) => (set_status (hcrc_update gzh s1 beg1) HCRC_STATE, false)
  | inr x => (x, true)
  end.
Proof using . intros X l H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment. rewrite H. reflexivity. Qed.
Lemma stg_com_eqN : forall X, ds_status X = COMMENT_STATE ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflChainA_M.stg_com gzh X =
  (let '(st0, b) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment gzh X in if b then (set_last_flush st0 (-1), Some Z_OK) else (st0, None)).
Proof using . intros X Hs. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflChainA_M.stg_com. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment_eq gzh X Hs). Qed.

Local Ltac weaken_out Hag :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  eapply agree_out_weaken; [exact Hag | intros y [Hy|[]]; left; exact Hy].

Theorem st_comA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB D_COM
  (fun X => ds_status X = COMMENT_STATE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.P_COMA gzh ds X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflChainA_M.stg_com gzh)
  (fun _ => D_HCRC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.Q_COMA ds).
Proof using AMEMCPY CRCZF HATOP HF HFRAME HGA HGS HGX HGd HK96 HL HLIVE HROMI HWF TFBITS.
  intros regs regs0 m1 m X HDI (HAF & HFR & HSPL & H176 & HHP) HREG (Hst & (HSI & Hok & EG)).
  specialize (H176 eq_refl). rewrite HGd in EG.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (HPL : PBL < 2 ^ 31) by lia.
  rewrite (stg_com_eqN X Hst).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_entA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs regs0 m1 m X
              HDI HAF HFR HSPL H176 HREG EG ltac:(lia))
    as (R1 & M1 & m1a & Hms1 & Hag1 & HAF1 & HFR1 & HSPL1 & H1761 & Hno & Hso & K31 & K41).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_ent_pc in Hms1.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_1.opt_caseN (gzh_comment gzh)) as [(l & EC)|EC].
  2: {
       rewrite EC in Hms1. destruct (Hno EC) as (Em1 & HDI1 & HR1). subst m1a.
       hstep HHP HDI HDI1 HHP1.
       rewrite (gzx_com_noneN X EC). cbn [fst snd].
       pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.set_status_keepsN X HCRC_STATE) as (Sg & _).
       exists R1, M1, m1.
       split; [exact Hms1|]. split; [weaken_out Hag1|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.KeepA6a.keep_reflA|]. split; [exact HDI1|].
       split; [exact K31|]. split; [exact K41|].
       split; [split; [exact HAF1|]; split; [exact HFR1|]; split; [exact HSPL1|];
               split; [intros _; exact H1761 | exact HHP1]|].
       split; [exact HR1|].
       unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.Q_COMA. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_s; exact HSI | exact Sg]. }
  rewrite EC in Hms1. destruct (Hso ltac:(rewrite EC; discriminate)) as (HDI1 & HN1 & HagE & HgrE).
  pose proof (heap_frameN m M1 HHP HagE HgrE) as HHP1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.hstr_okx in Hok. rewrite EC in Hok. cbv beta iota in Hok. rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.nul_lenAN in Hok.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.nul_len_leN l) as Hnl.
  rewrite (gzx_com_someN X l EC).
  destruct (cm_loopA (Datatypes.S (length l)) R1 regs0 m1a M1 X (ds_pending X) l HDI1 HAF1 HFR1 HSPL1
              (H1761 : FCC M1) HHP1 HN1 EG EC HSI HPL Hok ltac:(lia))
    as (R2 & M2 & m1b & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.sum_caseN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm (Datatypes.S (length l)) gzh l X (ds_pending X)))
    as [((s1 & beg1) & Er)|(x & Er)];
    rewrite Er in Hms2, HDI2, Hpost |- *; cbn [str_res_pcC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA fst snd] in Hms2, HDI2 |- *.
  2: {
       exists R2, M2, m1b.
       split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
       split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
       split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI2|].
       split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|].
       destruct Hpost as (A10 & A2).
       split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HHP2|]. split; [exact A2 | exact A10]. }
  destruct Hpost as (HFC2 & HN2 & SI1 & EG1).
  pose proof (HFC2 : SPLD176 S sp M2) as H1762.
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_A.cm_enA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS R2 regs0 m1b M2 s1 beg1
              HDI2 HAF2 HFR2 HSPL2 H1762 HN2 EG1 ltac:(lia) ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HAF3 & HFR3 & HSPL3 & H1763 & Hdc & Hcr & Hfr3).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_A.cm_en_pc in Hms3.
  pose proof (HN2 2%bv SP ltac:(creg_in)) as P2. pose proof (HN2 21%bv 2147450880 ltac:(creg_in)) as P21.
  pose proof (HN2 19%bv S ltac:(creg_in)) as P19. pose proof (HN2 8%bv (S + 40) ltac:(creg_in)) as P8.
  destruct (Bool.bool_dec (negb (gzh_hcrc gzh =? 0) && (beg1 <? ds_pending s1)) true) as [Ec|Ec].
  -
    rewrite Ec in Hms3. destruct (Hcr Ec) as (HDI3 & A1 & A10 & A11 & A12 & A18 & A9).
    hstep HHP2 HDI2 HDI3 HHP3.
    pose proof Ec as Ec2. apply andb_prop in Ec2 as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_4.call_crczN ROM mem S p zp ds flush ra sp RNG K HA HF HROMI ltac:(lia) CRCZF R3 m1b M3 s1 beg1
                ((waddr! (AddrAU.f_deflate + 0x224c)) : word) HDI3 HAF3 ltac:(apply ret_ok_even; reflexivity) A1
                ltac:(rewrite Hfr3 by reflexivity; exact P2) A10 A11 A12 ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & B10 & B2 & Hfr4 & Rcr).
    hstep HHP3 HDI3 HDI4 HHP4.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA M3 M4 _ regs0 Hag4
                ltac:(intros x Hx; cbn [in_franges] in Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A in Hx; lia) HFR3 HSPL3)
      as (HFR4 & HSPL4).
    pose proof (FCC_agree M3 M4 Hag4 (H1763 : FCC M3) : SPLD176 S sp M4) as H1764.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_e2A ROM mem S p zp ds flush ra sp RNG K HA HF R4 regs0 m1b M4 s1 _ HDI4 HAF4 HFR4 HSPL4
                H1764 B2 ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P21)
                ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P19) ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P8)
                B10 ltac:(rewrite (Hfr4 18%bv) by reflexivity; exact A18)
                ltac:(rewrite (Hfr4 9%bv) by reflexivity; exact A9) ltac:(lia))
      as (R5 & M5 & Hms5 & HDI5 & HAF5 & HFR5 & HSPL5 & H1765 & HR5 & K35 & K45).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.crc_pending_eqN in HDI5, HR5.
    hstep HHP4 HDI4 HDI5 HHP5.
    unfold hcrc_update. rewrite Ec.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.set_status_keepsN (crc_pending s1 beg1) HCRC_STATE) as (Sg & _).
    assert (EGc : ds_gzhead (crc_pending s1 beg1) = G)
      by (unfold crc_pending; rewrite DeflateSetters.gzhead_set_strm; exact EG1).
    exists R5, M5, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
    split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI5|].
    split; [rewrite K35, Hfr4, Hfr3, K32 by reflexivity; exact K31|].
    split; [rewrite K45, Hfr4, Hfr3, K42 by reflexivity; exact K41|].
    split; [split; [exact HAF5|]; split; [exact HFR5|]; split; [exact HSPL5|];
            split; [intros _; exact H1765 | exact HHP5]|].
    split; [exact HR5|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.Q_COMA.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_s; rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.crc_pending_eqN; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_adler; [exact SI1 | lia]|].
    rewrite Sg, EGc. symmetry. exact EG.
  - apply Bool.not_true_is_false in Ec. rewrite Ec in Hms3.
    destruct (Hdc Ec) as (HDI3 & HR3).
    hstep HHP2 HDI2 HDI3 HHP3.
    unfold hcrc_update. rewrite Ec.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.set_status_keepsN s1 HCRC_STATE) as (Sg & _).
    exists R3, M3, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI3|].
    split; [rewrite Hfr3, K32 by reflexivity; exact K31|]. split; [rewrite Hfr3, K42 by reflexivity; exact K41|].
    split; [split; [exact HAF3|]; split; [exact HFR3|]; split; [exact HSPL3|];
            split; [intros _; exact H1763 | exact HHP3]|].
    split; [exact HR3|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.Q_COMA.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_s; exact SI1|].
    rewrite Sg, EG1. symmetry. exact EG.
Qed.

End Walk.
End FXG.
