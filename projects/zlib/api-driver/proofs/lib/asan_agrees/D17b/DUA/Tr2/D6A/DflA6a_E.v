(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 427a4b47b11fa20f1ab8abbbd8210151 *)
(*                    (ASan deflate() G4, footprint form): the composition after the lz call, part 1: what a step between two DI facts over the same m1 keeps (the memories agree outside the kit's write set GD, the later one maps what the earlier did, the heap by the frame argument, deflate()'s frame and spill cells), the end predicate PEND (the rest of the run to D_TRL or to the epilogue) with its transitivity, and the flush_pending tail from +0x27a0 (bd_fpA). Kit: DflA6a_1's (               ). *)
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
Ltac2 kr_t_DflA6a_E () := KReplay.lz_vm "#$J&C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF!szi!ty+5FRMSD!syp4SPL!sxjflA6a_A3GCK!z225Logic2eq00C8!z&UPropExec4getrK!{XD!|m>1Z!|f/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zw!sjY8DSLayout6p_strm!zmsrwin!theheadC56Stdlib6ZArith6BinInt1Z3mulC!#3tq<ds_hash_sizeI!xi?0!zU83and00!tdf9SendModel4BINV!u^s>ds_lit_bufsize!w&<2le!tIs:ds_pending!t%f5T!s<$tr_alignC!w[8not!t9l?tr_stored_blockK!#;XB2!#3H?1!{$wlooka!|J@2lt!|f=pow!~mg<FlushPendF6a7fp_preAC>!#8llE3FXG4Walk7bd_stgA!vktcs_avail_out!t's7ds!#6y$!#34e!s~&Lz=flush!|o+!#7|p6dka_fr!#Bap5dsh_K!txwhiC;!s|a7!#:$$A:HIGHMEM_LO!|E=sub!v8q<region_facts!tF=add!#<Xa8p_window!{Is9ds_w_size!#>Jdprev!slb=p!|#'_bu!#B[Y8Z!ta'zp!~t$!w^;6of_natC!#8n;length!#<Mscs_out_!vL]!uW'5zp_in!tnf6ZIface7arr_len!uhs8cs_input!#9Rx4PEND!t%y6fp_res!#MHnB7gd_selA!#ML9x00I!y,U4LibA5ExecF7mstepsF!#T8h6Segs6a8s6a_segs!#O8_mkst!tcn7s6a_rom!wep9!we%_pc!#YA;4bool00!}tY9!#P&$Tac6reg_in!#Ev;4list!#Qx3!sF31K!tuA2!#:6<eqb!#5S;4negb!#A/o:clear_has!#6Qtset_inser!#D2s?set!#Jf$_sta!t-u<set_str!t'%!#:I;eq_de!zP36Specif7sum!zP&!sf;7eqb_neq!zqV6Common7RunDraw:atop_rang!#>pV3Lib8RunConst4ATOPI!#Z><0I4!uE&9micromega:ZM!s1';!uZ%!tG$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#];A3!t6K!~j=3nat!sEC1!vBN1I!#3|@!w676VarMap1t02I!sD?!sb75Tauto8GFormula08I!v1C7!sQ'0C!su;5eKind!u@=uni!t\?4kind!vT8!t|34K!t|L1!yA>5PExpr!z^F3Op2!spG!#8j=!ur$!uRG7!v}<8B!sJ&C!yn@CZ!sT$Checker_sound!#el72eq!#:lC1!t:A=!t:0C!zD<4f!y/5!tS%5False!#6I=6eqb_eq!#]^78eq_ind_r!sD86!sD%!#F$x:pend_trans!#G1ybd_fpA!#BJnD8call_taA!#E+U5Hoare;ret_ok_even!#4A?3!sD@!|ZF3!}LI3!|aF5!t<E4!w-g7TrApi6a:FB_FRAME!#tOh<TrAlign!t&$9TA_CLOB6a!#G5X6MemRel9!s7$_out!#\Vq7Fbits6a!{{y;frame_keepD!#\Ip2G!#R1y9di!sS%!t-{gd_!v4$!t-z:heap_stepA!#9<73and01!#OystaretAC!#TH_=!#TH%!#7M%!tqf>DeflCallTsbF6a;!#6N$sb_gA!#4]H!#49E7!twg=TrStored!#4?$S!#4?o8Callee6a6AM_STK!u#u9SB!#5<&!w|u4Ftsb!zooC:gd_tsb!zp$!s~o<!s~+_pc!#a\sset!$#6$!#cWpse!#rww!tx$!#58w8di_grow!$0wo9:rwin!s~$!#CJp9call_amsA!w~m8arr_fill!~|p=!sL$mem_clob!#O}<prod00K!sFA1!udm3arr!#AsX?FlushBlockModelAk_!$%31!#=zykeeps_la!#3ep9gd_ms!#4ds8gd_re!~ev8set_sli!#x+Y7BitsLib2BR!#DjqFd!swrRZ!#yow!#zqw7ds!#z%$!{ax>!#i<+_eqA".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflCallTsbF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrAlignApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrStoredApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a.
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



Local Abbreviation GD := (DeflKit6a.GD S p zp ds sp K FR).
Local Abbreviation GCK := (DflA6a_A.GCK S p sp).

(** * Two DI facts over the same m1 *)
Lemma di_agreeD : forall m1 m M X X', DI m1 m X -> DI m1 M X' -> agree_out GD m M.
Proof.
  intros m1 m M X X' HDI HDI'.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & (_ & _ & _ & _ & Eo & Ho & _)) & _).
  pose proof HDI' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG' & _ & _) & (_ & _ & _ & _ & Eo' & Ho' & _)) & _).
  intros x Hx. rewrite (HAG' x); [| intros Hin; apply Hx; exact (GDo_GD _ _ _ _ _ _ _ _ _ Hin ltac:(lia))].
  symmetry. apply HAG. intros Hin. apply Hx. exact (GDo_GD _ _ _ _ _ _ _ _ _ Hin ltac:(lia)).
Qed.

Lemma di_growD : forall m1 m M X X', DI m1 m X -> DI m1 M X' -> forall x, m x <> None -> M x <> None.
Proof.
  intros m1 m M X X' HDI HDI' x Hx.
  pose proof (di_agreeD m1 m M X X' HDI HDI') as Hag.
  pose proof HDI' as (HB' & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF' & _) & _) & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & MS' & MP' & HGR').
  unfold mapped, dsl_SIZE in MS', MP', MF'.
  pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM. unfold ZRF in HM.
  repeat match type of HM with Forall _ (_ :: _) => apply Forall_cons_iff in HM; destruct HM as [? HM] end.
  cbn [fst snd] in *. unfold mapped, ds6_SIZE, zsl_SIZE in *.
  destruct (DflA6a_9.in_frbA GD (bv_unsigned x)) eqn:E.
  - apply DflA6a_9.in_frbA_iff in E. unfold DeflKit6a.GD, DeflKit6a.Fd, ZRF in E. cbn [in_franges tl] in E.
    unfold ds6_SIZE, zsl_SIZE, DEFL_FR6a in E. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. unfold DEFL_FR6a in HKF.
    destruct E as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[]]]]]]]]];
      first [ apply MF'; lia | apply MS'; lia | apply MP'; lia
            | apply HGR'; match goal with M0 : forall y : word, _ -> mem y <> None |- _ => apply M0; lia end ].
  - rewrite (Hag x); [exact Hx|]. intros Hin. apply DflA6a_9.in_frbA_iff in Hin. rewrite Hin in E. discriminate.
Qed.

(* deflate()'s frame [SP, sp) is not in GD *)
Lemma gd_frameD : forall x, in_franges GD x -> ~ (SP <= x < sp).
Proof. intros x Hx. exact (out_GD _ _ _ _ _ _ _ _ _ _ _ HH x Hx). Qed.

(* deflate()'s frame and spill cells across a change outside it *)
Lemma frame_keepD : forall (m M : word -> option byte) (F : franges) (regs0 : bvmap 5 word),
  agree_out F m M -> (forall x, in_franges F x -> ~ (SP <= x < sp)) ->
  FRMSD sp m regs0 -> SPLD S p flush sp m -> FRMSD sp M regs0 /\ SPLD S p flush sp M.
Proof.
  intros m M F regs0 Hag HFo HFR HSPL.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold DEFL_FR6a, HIGHMEM_LO in *. unfold FRMSD, SPLD, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split; repeat split;
    (eapply cell_agree_out; [exact Hag | intros x Hx Hin; apply (HFo x Hin); cbn in Hx; lia | lia | lia | eassumption]).
Qed.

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

(** * The heap across a step between two DI facts *)
Lemma heap_stepA : forall m1 m M X X', HEAP m -> DI m1 m X -> DI m1 M X' -> HEAP M.
Proof.
  intros m1 m M X X' HHP HDI HDI'.
  pose proof (di_agreeD m1 m M X X' HDI HDI') as HagG.
  pose proof (di_growD m1 m M X X' HDI HDI') as Hgr.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  assert (HagO : agree_out (ZRFo K S sp p zp ds (OLEN0 + AV0)) m M).
  { eapply agree_out_weaken; [exact HagG|].
    unfold DeflKit6a.GD, DeflKit6a.Fd, ZRF, ZRFo, DEFL_FR6a in *. cbn [in_franges tl]. intros x Hx. lia. }
  apply (HFRAME L RNG st LB m M (DStA6a_Y.lz_ivlsA (ZRFo K S sp p zp ds (OLEN0 + AV0))) HHP).
  - exact (DStA6a_Y.munch_of_agreeA _ _ _ HagO).
  - exact (ShadowKitA.wmono_grow s6a_segs m M Hgr).
  - apply (DStA6a_Y.forall_ivlsA (AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096))).
    apply (DStA6a_Y.lz_client_rngA CI LB K S sp p zp ds (OLEN0 + AV0)); [exact HATOP | lia | lia | exact HLIVE].
Qed.

(** * The rest of the run from a point after the call: to D_TRL or to the epilogue with the result *)
Definition PEND (regs0 : bvmap 5 word) (m1 : word -> option byte) (R0 : bvmap 5 word) (pc : word)
    (m : word -> option byte) (r : deflate_state * option Z) : Prop :=
  exists R M,
    mstepsF s6a_segs RNG (mkst R0 pc m s6a_rom)
      (mkst R (match snd r with None => dstg_pc D_TRL | Some _ => pc_epiA end) M s6a_rom)
    /\ DI m1 M (fst r) /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    /\ match snd r with
       | None => dregA S p flush sp D_TRL (fst r) R
       | Some rc => getr R 2 = zw SP /\ getr R 10 = zw rc
       end.

Lemma pend_trans : forall regs0 m1 R0 pc0 m0 R1 pc1 m' r,
  mstepsF s6a_segs RNG (mkst R0 pc0 m0 s6a_rom) (mkst R1 pc1 m' s6a_rom) ->
  getr R1 3 = getr R0 3 -> getr R1 4 = getr R0 4 -> PEND regs0 m1 R1 pc1 m' r -> PEND regs0 m1 R0 pc0 m0 r.
Proof.
  intros regs0 m1 R0 pc0 m0 R1 pc1 m' r Hms K3 K4 (R & M & Hms2 & HDI & HAF & HFR & HSP & HHP & K3' & K4' & Hpost).
  exists R, M. split; [eapply mstepsF_trans; [exact Hms | exact Hms2]|].
  do 5 (split; [assumption|]). split; [rewrite K3'; exact K3|]. split; [rewrite K4'; exact K4 | exact Hpost].
Qed.

(** * The flush_pending tail: +0x2784 -> flush_pending(strm) -> +0x278c -> D_TRL, or Z_OK with last_flush := -1 *)
Definition fp_res (X : deflate_state) : deflate_state * option Z :=
  let s := flush_pending X in
  if cs_avail_out (ds_strm s) =? 0 then (set_last_flush s (-1), Some Z_OK) else (s, None).

Lemma bd_fpA : forall (regs0 : bvmap 5 word) m1 R m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m -> GCK R -> getr R 13 = zw strm ->
  FlushPendF6a.fp_preA ds X -> 0 <= cs_avail_out (ds_strm (flush_pending X)) < 2 ^ 31 ->
  PEND regs0 m1 R ((waddr! (AddrA.f_deflate + 0x2784)) : word) m (fp_res X).
Proof.
  intros regs0 m1 R m X HDI HAF HFR HSPL HHP HG P13 Hpre Hao.
  destruct (DflA6a_B.gd_fpA ROM mem S p zp ds flush ra sp RNG K HA R m HG P13) as (R1 & Hms1 & HG1 & A10 & A1 & Hfr1).
  pose proof HG1 as (G2 & _).
  destruct (FlushPendF6a.call_fpA ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HK96 TFBITS AMEMCPY HF
              R1 m1 m X ((waddr! (AddrA.f_deflate + 0x278c)) : word) HDI HAF A10 G2 A1
              ltac:(apply ret_ok_even; reflexivity) Hpre)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & R22 & R21 & Hfr2).
  destruct (frame_keepD m M2 GD regs0 (di_agreeD m1 m M2 X _ HDI HDI2) gd_frameD HFR HSPL) as (HFR2 & HSPL2).
  assert (HG2 : GCK R2).
  { unfold GCK, DflA6a_A.GCK in *. destruct HG1 as (Q2 & Q18 & Q27 & Q21 & Q26).
    repeat split; [exact R22 | rewrite (Hfr2 18%bv eq_refl); exact Q18 | rewrite (Hfr2 27%bv eq_refl); exact Q27
                  | rewrite (Hfr2 21%bv eq_refl); exact Q21 | rewrite (Hfr2 26%bv eq_refl); exact Q26]. }
  destruct (DflA6a_B.gd_fpretA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 (flush_pending X) HDI2 HAF2 HFR2 HSPL2 HG2 Hao)
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & HG3 & Q0 & Q1 & Hfr3).
  pose proof (heap_stepA m1 m M2 X _ HHP HDI HDI2) as HHP2.
  pose proof (heap_stepA m1 M2 M3 _ _ HHP2 HDI2 HDI3) as HHP3.
  exists R3, M3. unfold fp_res. cbv zeta.
  assert (Hms : mstepsF s6a_segs RNG (mkst R ((waddr! (AddrA.f_deflate + 0x2784)) : word) m s6a_rom)
                  (mkst R3 (DflA6a_B.gd_fpret_pc (flush_pending X)) M3 s6a_rom))
    by (eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]).
  assert (K3 : getr R3 3 = getr R 3)
    by (rewrite (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl), (Hfr1 3%bv eq_refl); reflexivity).
  assert (K4 : getr R3 4 = getr R 4)
    by (rewrite (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl), (Hfr1 4%bv eq_refl); reflexivity).
  unfold DflA6a_B.gd_fpret_pc in Hms.
  destruct (cs_avail_out (ds_strm (flush_pending X)) =? 0) eqn:E; cbn [fst snd].
  - split; [exact Hms|]. do 5 (split; [assumption|]). split; [exact K3|]. split; [exact K4|].
    destruct (Q0 eq_refl) as (Q10 & Q2'). split; [exact Q2' | exact Q10].
  - split; [unfold dstg_pc; exact Hms|]. do 5 (split; [assumption|]). split; [exact K3|]. split; [exact K4|].
    destruct (Q1 eq_refl) as (Q11 & Q13). destruct HG3 as (Q2 & Q18 & Q27 & _).
    unfold dregA, dreg_of. intros r v Hin. cbn [app In] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]; injection Hin as <- <-; assumption.
Qed.

(** * block_done's tail from +0x2270 *)
(* the model's block_done stage (Deflate.deflate_blocks' block_done branch before flush_pending) *)
Definition bd_stgA (X : deflate_state) : deflate_state :=
  if flush =? 1 then tr_align X
  else if negb (flush =? 5) then
    let s := tr_stored_block X None 0 0 in
    if flush =? 3 then
      let s := clear_hash s in
      if ds_lookahead s =? 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s
    else s
  else X.

(* clear_hash as the code does it: head[hash_size - 1] := 0, then the fill of [0, hash_size - 1), then (zlib 1.4)
   slid := 0 *)
Lemma clear_hash_eqA : forall X h, ds_hash_size X = h ->
  clear_hash X = set_slid (set_head (set_head X (arr_set (ds_head X) (h - 1) 0))
                                    (arr_fill (ds_head (set_head X (arr_set (ds_head X) (h - 1) 0))) 0 (h - 1) 0)) 0.
Proof. intros X h <-. unfold clear_hash, NIL. destruct X; reflexivity. Qed.

Lemma keeps_laA : keeps ds_lookahead true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Hypothesis TALIGN : TrAlignApi6a.tr_align_run6aF.
Hypothesis AMSET : asan_memset_run6aFk.

Local Ltac gck_via HG Hfr :=
  unfold GCK, DflA6a_A.GCK in *;
  let Q2 := fresh "Q2" in let Q18 := fresh "Q18" in let Q27 := fresh "Q27" in
  let Q21 := fresh "Q21" in let Q26 := fresh "Q26" in
  destruct HG as (Q2 & Q18 & Q27 & Q21 & Q26);
  repeat split; [rewrite (Hfr 2%bv eq_refl); exact Q2 | rewrite (Hfr 18%bv eq_refl); exact Q18
                | rewrite (Hfr 27%bv eq_refl); exact Q27 | rewrite (Hfr 21%bv eq_refl); exact Q21
                | rewrite (Hfr 26%bv eq_refl); exact Q26].

Lemma bd_tailA : forall (regs0 : bvmap 5 word) m1 R m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m -> GCK R ->
  getr R 11 = zw flush -> getr R 13 = zw strm -> rwin m HD (2 * hs) ->
  (flush = 1 -> BINV PBL X /\ ds_pending (tr_align X) <= PBL) ->
  (flush <> 1 -> flush <> 5 -> BINV PBL X /\ ds_pending (tr_stored_block X None 0 0) <= PBL) ->
  (flush = 3 -> 0 <= ds_lookahead X < 2 ^ 31) ->
  FlushPendF6a.fp_preA ds (bd_stgA X) -> 0 <= cs_avail_out (ds_strm (flush_pending (bd_stgA X))) < 2 ^ 31 ->
  PEND regs0 m1 R ((waddr! (AddrA.f_deflate + 0x2270)) : word) m (fp_res (bd_stgA X)).
Proof.
  ltac2:(KReplay.run1z (kr_t_DflA6a_E ()) [] "#-y{p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LQ!ss&8!sa%?O1S1@pB1000S1AQ1>Q1Ag003nS1Bg005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006_S1Df3f1f0O<g0086S1E!sY>Q1Df2O8g009JS1F!s>$f3f6O3g00:]S1G!sc,5flush!sI%4O5S1Hp,6AHEAPap,1Lp,3RNGp,2stp,2LBf5O5g00;oS1I!tP-spf7O4S1Jg00=@S1K!v7%=ZS1Lf8g00>[S1MQ!wA$?>S1NQ11Q!wT%OO1S1Pg00?\S1Qg00@8S1RQ15Q1PO2dO3S1SO2g00@[S1T!u#'O1O3Q!t5$Q1Lf9Q!t'$Q!s~&2!s+$!x5&UO1S1VO1S1WQ1QQ!t%&W!t%&XO2Q1Tg00A_S1Yp,1p!s\%Z!vJ$BeS1[f9g00D9S1\!sE%g00E?S1]!t<$!yE,^g00E\S1_!wR$O1O2S1`!ts$g00G9S1a!u2'!s_$3O1O3S1bg00GWS1cg00H2S1dQ1]g00IDS1e!so&!sU$!zK$fO2S1gf:!v,$JcS1hg00K?S1ig00LZS1jf:O1O1Q1gO2O2!z>%g00MlS1kQ1bO1S1lQ1k!vW$!t]1!wQ$mO3S1nO1S1oQ1cQ1dQ1gf<O2Q1hQ!t2$NES1pf<g00O^S1qQ1a!v,$P@S1rQ1rO4!tJ2!s+%!t=6!we,sO3S1t!t=$hQ1rg00P^S1uf<O1!u]$R;S1vQ!s7%g00RWS1wQ1^!sl'!s%+!su&x!s,%y!wF%z!u}0S4S1{!vs$g00TMS1|!t4%!tK/UkS1}g00WHS1~g00X`S20Q1|f=O1!s$%S2!sY$vQ21Q!t/%g00Z;!~+C!|v+ra!}^/p,2HAO<Q1v!s3$1K!su$[Q!su^HO<!uH+Q1D!x,&!t'&!t,$\e!t|ccQ!z:$^;g00_NS22!sL+O2S23!tB$!s9$Q!wt3OO1S24!vi$2!t]&_k!udfc!t@$1K!sF$!tN;yO1S25!y2$26O2O2S27!sd+Q1rp,1S!sb$g00aFS28p,1S!~F'!s%+!#3h'2Q24O1S29!y2'!s$+2Q!t-%!t''v!yt%acS2:!#3k%!w]$28Q!s7'Q1]Q1^g00bkS2;!#3K+2<!st4!zj&dES2=!st3!s7&Q!s]:Q!#4t&!sX+!s7'Q1`!t7;eKS2>!t73!s7&!~N$!t78Y!t73!s7&!vn4x!vW>!tP&fXS2?!y$$!tQ/!s8'Q28g00g^g00h>Q1ag00h^Q1~!vc'1O2O1Q1}!s92!t:0!t7&j9S2@!t7-v!t7$!s8'g00k!t/&lP!st:!s$1S2A!t/%27Q2Ag00miS2BfGfFfEQ1MQ1<!v,-!yo+!s%+!z55!sG+7O1S2C!vU%S2D!s,%E!s,%FO1!s$5S2GQ1QO3S2HfDg00oDS2IQ1|f!sk%6f0!ts'10ap,2fx!}MU!#>k$!}<$HAfHfGf@f?f>OBg0126S2JQ1>!s%$cg012PS2Kg013XS2!#?O%g014lS2M!tM$fI!v@&!u/$Q1R!s2%O2dO3Q1=efHg015mS2NO5Q!sZ'0g017@S2O!#>h+fHQ2NO5O4!xW$!#@E10O4S2P!s@$n!#?7+1Q!#>X$ZO3S2Q!#:e&cQ1o!sJ0!#?['2!#<0$2RO1S2S!#?N+2S!#?N$2TO2Q1Tp,1SO1O3!sw-b!sw93O1!#@<,!#>n%!sq%UO2!yP7!yD4!xt;V!vk-V!vk+S2W!tf0oQ1l!s/$!tl'2Q2UO2S2X!tK4!z{5!tQ+EO1S2YO1S2Z!t[9[!t[-[!t[-\O3!tL2!#7@$TQ1rO1O3S2]!sF3!wS/UO1S2^O1S2_!wS-_!v`&`O2S2a!ss,!sm0XO2S2b!sC,!}~%!#@^06Q15O1S2cQ1Kg018WS2dg0197S2e!z@$:>S2fQ2cQ2UQ!s/&T!s/&1S!s8'`!s8'Xg01:^S2gQ2cO1S2hO3S2iO3O3O3S2jO3O2g01;>S2k!t{0f1O2S2lQ1LfK!s2%m!x2'i201rpB1120!#4=-i211RpB0121O2Q!}E-Q2KQ!};'!|Z+JQ2HfIQ!|n1Q!|i0I!|i-!|U8!w\%W!#4$%n!|c+o!#M4%2p!|f;!|V$O3S2q!|J6S2r!|MEO3S2s!|<+!{_$O3S2t!sk,u!{R<sO2S2v!sa'[!sa&w!zU5!tB%P!sG&x!zc1y!sT8!zS$O3S2zO2S2{!zG92nO2S2|!zG?S2}!yV$KQ2dQ2ef0!yp's!s/'q!s/'x!s/'z!s/'nQ!y~%~!y~&30O3S3!y,$kO3S32!t[&!yv%Lf1O2!vV'!yn5!yi%Q2BfLfK!yN+IQ1|fH!~I$6f0!z#>LQ2HfK!z#@K!z#4!yP%!xv%!x7%!v,%!u02N!|$$33!u3=!td;MQ2HfL!td11!td1L!#9P=1O4S34!{y02|!{d%35!#9I82Q2qO2S36!#8z@2vQ!{',!{$93!{$%37Q!zr43Q!zd238!sF3zO2S39!zV73!zV%3:!#5w?!wL/1Lf3!wI%;Q1LfO!s2%<!wU;Q2BfPfOfNQ2HfM!yZ&L!yZ+!wn7OQ2HfN!wn13!wn1N!wn>4O4S3=Q!#4i15Q!#4[+3>!wu95!wu&?!#=qC5!wU&@!x#D6!sP&A!x#56!x#4B!sF3!x#$C!x#76!x#&D!x#O6!ws%EQ1LfR!s2%F!x#<!vy65O4S3G!vy03D!vr&H!vr96!vr&I!vrA3A!vhD7!vh$!ve57!ve2!sC3z!sC1!s@-n!s@/!v\E7!vP%JQ1LfS!s2%K!v\9Q2BfTfSfRQ2HfQ!{[&P!#67+J!z\39!z\/L!vh99!vh&M!z\D9!z2&N!vrD:!sP&O!vu5:!z\4P!sF3!z\$Q!v{7:!z\&R!v~O:!vr%SQ1LfV!s2%T!v~:!z@0R!vV&U!vV9:!vV&V!z@BO!vLD;!z@:;!z@?;!z@<;!vC&W!vCO;!v7%XQ1LfW!s2%Y!vC7Q2BfXfWfVQ2HfU!zA&T!zA,!z;-<!z;/Z!vc9=!vc&[!z;D=!yi&\!vmD>!sP&]!vp5>!z;4^!sF3!z;$_!vv7>!vv&`!vvO>!vj%aQ1LfZ!s2%b!vv8!v72>!v7&c!ytB]!v,D?!yt:?!yt??!yt<?!#56S?!um%dQ1Lf[!s2%e!uy5Q2Bf\f[fZQ2HfY!yo&X!yo,!v:-@Q!#Ib7!yH3A!xv&f!vADB!sP&g!vD5B!yH4h!sF3!yH$i!vJ7B!yH&j!vMOB!vA%kQ1Lf^!s2%l!vM6!xt0g!uYDC!xt:C!xt?C!xt<C!xtTC!uA%mQ1Lf_!s2%n!uM3Q2Bf`f_f^Q2Hf]!xr&\!xr,!xK-D!uF&!umBF!xH&o!up5F!xH4p!sF3!xH$q!uv7F!xH&r!uyOF!um%sQ1Lfb!s2%t!uy4!u=8G!x+:G!x+?G!x+<G!x+TG!t}%uQ1Lfc!s2%v!u11Q2BfdfcfbQ2Hfa!x&&`!}v0!uJ1I!wa&w!uM5I!wa4x!sF3!wa$y!uS7I!wa&z!uVOJ!uJ%{Q1Lff!s2%|!uV1fA!#F53IO4S3}!th0J!#U?&^!#Ti$3~!u>%!#o`%!#^L52RO1S40!#^',41O2S42O1S43!v72J!#]U/!#fU$!t7%44!vO&!t/2!s%D1!s%?25O!#_q1O1S45O1S46!s@5!sP57!u6>1Q1V!sL%8!u9&9!#7{/!s_;40O1S4:!sZ&;!v~&!#q9'2D!#l6$S4<!y+/!vX1!tH'=!sl&>!sl'!#n<0:O1S4?!st%@!y]'Q2BfifhfgQ2HffQ2IQ2dQ1Bg01;^S4A!#}T32S4BQ1jfeO1!sP+<;S4CQ!sS/mO2S4DO1S4E!sL%!sD0sO2S4F!s?+Q1ug01<YS4GQ1pfeQ!#|R%Q!#|M%S4HO1S4I!s8$O2g01>1S4Jg01?LS4Kg01@lS4LQ4I!sF$!s'-4In010!s#$20000Q4H!s71fe!s6-100!sD01!~K'!w<'LQ!{g$43O3S4M!x@0MQ!zq$!y94MQ!xv?MQ!x`$!xJ1MQ!x/$!wi,g01BIS4N!v}0g01BiS4OQ1nQ1oO2Q!s1'Q2BfnfmflQ2Hfk!x?+Q!w}%j!w}'Q!w`,!wP0Q!wK%j!wK5PO1S4Q!wK&Q4JQ4KQ4LQ4Q!w<4Q!w<3P!w<2j!w<GnQ1a!s%$!vO$2dQ4Af1f0O2S4RQ!#g:$!$'Z%f2f1O3S4SO1S4T!#</&!sC'1f0O3S4UO1!sn,!#gk$4V!sn$!sW%S4WQ4T!sI,3f2O2S4X!sI-g01CI!tR%f0n20!u,'1!uL$000i221ypB0122i231x!s1$3S4Y!uA&4WpB1122!s+$3S4Zf0!|o3g01Cjp,2rcO1!uq$h!#5[T!s%;!#5p:2Q45!#5R@!s$Gg01E7S4[!u3&O2Q1hQ!s5+!u<~!u<%!#7iF!s$B2O2Q1Qi241HpB2124S4\g01F<S4]Q1aQ2fg01FXS4^g01GDg01H0Q1ag01HY!s-%IB!s-&c!#6+%g01JAS4_!s=%Jjg01KIS4`!t<$3Q!s?$Q4`O2O3g01KhO2Q2gQ4^O1!s7$LTS4a!s5$g01M4S4b!{8$!s~$MRS4c!$3S%1N0S4dg01NTS4e!s;'O?S4fg01O^S4gQ4gg01P>S4hg01P^S4iQ!sQ&Q4fQ!sG$Q!sB$QBS4j!u#%QmS4k!z{$3O2S4lg01RPS4mg01S7S4!}Y%mO2O4g01SZS4oO7Q1qQ4g!tO$T:!t17Q!tH9Q!tC$Q4lQ4mQ!t%&!#9k+pO4Q4oO7O6O8g01T^!si,hO2S4qg01U@f0f2g01V2S4rQ2dg01VLS4sO2S4t!~9%g01Vlf0f2O2Q4sO3dg01WX!t;$rf1O3O4S4ui254__ff!xt$5i268__varmap!s8$6i275__wit!s5$7i284__x1!~M$8!sr$KQ1af0Q1m!#8$%af1!uD+3g01X7!#CF-!~n$8!~k,f3O2i297__arith!t4$9i2:;liafast_de!tX%:O3!zh%!#4f&B!#o-$4v!#6;3R!ue$Q4S!#5v%4U!s@'V!s@$!#5\&wQ4S!s@'X!s@-g01XT!#5S@;1m!uy$;i2<1n!s1$<S4x!#5S&w!u]$;!s+$<S4y!#5S-mf2!uA3D!tK$g01Y4S4zQ2dQ2k!s+$BfrfqfpQ2Hfo!#:~'f0Q1jfn!#:}In!#:}4{O1S4|!#:}4|!#:}3|!#:}2{!s71S4}fn!#;$0S4~!#;'0S50O1O6i2=1b!vG$=g01YRS51!x5'dQ!$<e%Q50!#sq%=f`Q2kf1O6!sB+!ucGm!uc452O1S53!uc453!uc353!uc252!uc254fm!uc1O2Q!u=0!$52'}Q1~Q20!ww/o!wwJo!u:55O1S56!u:56!u:46!u:35!u:37fo!#?yA1O1S58O2Q1vQ58!$@R%!w\/2O6!ua64~!sb'9!sb&9!sb&Q!{:%4!x2$2BftfsfrQ2Hfq!#C:,Cf0!v?,!v67p!v65:O1S5;!v65;!v64;!v63:!v63<fp!{/25=O1O6!uo%!xU'D!zl0=!v6+1Q4s!v6%!zl1CQ4sO1Q!w<5!yP,D!yP>!v5Fq!v55>O1S5?!v55?!v54?!v53>!v53@fq!u/2!xS&A!xS&A!y71!v#$3!y78!v12!w74!t$'B!t$&B!yU'!vG/!#xn6tQ2Hfs!#xn0X!t=$=f0!$4<61!#BH52YO!#Aa7S5C!#Pz$5!wo%=Q4B!$6]<1!t1:!s5+O!sz%E!t;9!tC,F!tC&G!t:=!#DO-!sA1!t,,S5H!t0;I!t0&J!xa3K!~p1S5L!v{&O4!xS&SQ4sf4O6!wT8sQ2Hfr!wT1WQ5D!s:&O4g01YnS5Mfvfu!x&&fXQ5DfsQ2IfrO1f0f?!#UL&s!tt&NQ4r!xn$eQ5NQ31O2O2S5OO2!sQ,f!sQ&P!sQ-P!sQ+QO2g01[OS5R!tG$Xfs!#<K$fofnfmfPfLf7O1f2f1O>O=Q2B!tn-!#4V-!z}%!}H>r!}H5SO1S5T!}H5T!}H4T!}H3S!s71fr!|C46ei2>4Hms1pB212>i2?3Hao!s3$?i2@3Hf!#Ay$@Q4Df2O6!s@%!s9'Bf1O6i2A2E5!s9$Ai2B2E!sr%Bi2C2F5!xe$!#48$1oQ4YQ!#O50mf1!#@`42kO3Q!#@[1!w4$Q2Hfn!#T[2m!vq,!t6%!#<Z4!zT3U!#7DBU!#4C'_Q2kf0!#7D4!tI$l!tI-Q2k!xJAl!xJ5VO1S5W!xJ5W!xJ4W!xJ3V!xJ2l!uh?!#9$JB!#DL1!vn%!#C/4!t+2!~t&X!#6{%X!#7}0_!#Bl'!tE@m!vj4!x6C!tF'Y!tF&Y!#8CJqQ2Hfp!#3m0UQ5L!s:&!#4Z'P!#@@&!sk7!#H$&!sk/TQ5K!s:&O4Q!#\z-!#Na&Q4OQ1bQ1l!s1-Q2Bfuft!#5T'!{E1q!v65!#<G3!v64!#pH%4xQ!#J_0!tU%f1O3S5Z!#M&2!#Lh$!#BN0xfwfvQ2Hfu!#Jb1t!{aOt!{a5[O1S5\!{a5\!{a4\!{a3[!{a2t!v'1S5]!~N3^!~N,S5_Q!#J]7^!zo'S5`f6Q4s!~T01jfsO1!#I&Nu!v?Ou!v?5aO1S5b!v?5b!v?4b!v?3a!v?2u!|TGc!|T&c!}t0S5d!v'%!}w9!xw%!si'e!si&e!}?2!vK$!|R7xQ2Hfw!|R1\!v=$=f0Q5GQ!#?H2!sS&!}X'S5f!tl%!}[;wQ2Hfv!sZ$S5g!s=+[Q5G!s=&O4flf4O!#a|$dQ1gfvO2S5h!u`$iQ1jfvO!$im+!sL,wO2S5i!sL,w!sL+Q2Bf|f{fzQ2HfyQ2IQ1jf!$\v$!}M$!se$yO2S5j!se,z!se+g01\l!tu$!$Xqap,2HFp,6TALIGNfaf~f|f{Q2WQ42fzfyg01^BS5kQ2tQ4r!#Zz$O2S5lO2f1f0Q4\Q!#`_$1a!#_T&Q!#_M+_GQ1aQ!#_P$2O2f!s:$eS5m!{,$O4S5nQ!#__%Q4d!#]wSg01`CS5oQ1aQ!s+%!#^&$41O2S5p!#^8,!#GN&2^!zG,q!#am$!sJ4!s%,;O!#FO,O1S5!uq$!#Y@$`fS5tQ!#``%!$q;%2S5u!#_B%S5v!#`K,aMS5w!#`NT!uJ$g01b1S5x!uO$lQ5uO3S5y!u--9O1S5z!uC$5tQ!sO,pO3S5{!t^&!t7B{!sa$!sS'S5|O7O8Q4qQ4u!#`G$!#`;$!#`2$!|e$8i2D4__x!~a%D!xq&!$dF%8Q41Q5qO2Q5rO!#m7$5!#{U$!sF%2f1f2O2S5~Q5zO2!s7$!w|%60O2Q1hQ60Q60O2S61!#}5,128!s+$Df0!$k0'p,4HK96O3S62!#`k$!#`\$!t<-3g01bTO2Q4!}S$hQ42!#|e+DO2O2S63O2efQf@O1fMf9O1fDON!$WE+2JQ1A!s%$!$Ng8c!#M[%5F!$\<+5F!$a^+~!$O&3Wf0!$J0-!$|zJQ1Dp+01A!#94$}O1!$n;%!$|{B0O8S6!$Qq$!#cL&!$[o%ckS65!$Sz&66Q!#v:$!$MA$ef!$Sz3g01eFS67g01fM!tC-dsQ42O4S68f~f0!#vm&O2i2E2m'!y:$E!#8}%!$[?/!vxCdQ5Gp+01@!v`4t!v`&S69!vcY!#<q%~!vc'!v>+!u|/!$'s2Q67Q68!t`$!u]/!uW1Q2B!t/$!wq$!u4&Hf~!#84%}!#84+!uvEf!uv&B!uv%!ub[D!ub$!t^$!ue@1Lfh!}e$6:!un;B!un7!u>Dg!u>&C!x612!x6,!uOYE!uO+B!uO=1Lf4!uL%!uX$i!{=5!uU,C!uU5!x=&F!t>$!vl$Q2H!uC&I!tL-!xC&!uz<i!uz&E!uz14!uzcG!uz+D!xK>EQ1Lfk!u}%<!ut;E!ut/!u>;j!u>&F!u>15Q2tf1!u>^Hf1!u>&E!#5/K1O8S6=!uc4JQ1Lfl!uc%>!uc;Ff1!$11,p+01Jp+01I!tZ$!xQ&G!xQ,F!xQ+!v37l!v3&H!v317Q2tf3!v3^Kf4!tN&H!v3L4O8S6?!v34SQ1Lfo!v3%@!v3;If4!v3+!t}VLf5!t}&I!t}L5O8S6A!t}4XQ1Lfp!t}%B!t};Jf5!t}%!x0&Np+01M!tX$!x0&K!x0,J!}[,!uMRNf7!sj&K!uML8O8S6C!uM4aQ1Lfs!uM%D!uM;Mf8!uM&!t8G9O8S6E!t84dQ1Lft!t8%F!t8;Nf9O3!v]+Rp+01Qp+01P!v]&O!v],N!v],!t`C;O8S6G!t`4kQ1Lfw!t`%H!t`;Qf<!t`$!sc3mQ1Lfx!sc%I!sc;Rf=O3!uC&Vp+01Up+01T!uC&S!uC,R!~+,!#8x0E!t0%JQ1Lfz!s2%K!t<;Uf@O3g01gdS6L!tA$fAg01iF!v=AO7S6!zb$Yg01jWS6!zt$X!sg&!t#$!tt&UO1!u6$f9O7g01l7S6Op!wn+O!$jV$!%AV%!s_$YO3Q!%AT:AO5S6P!yj&!s[&!vG$Z!s[>BO5S6Q!vp&[!sT$!t6$!vp&X!vp,W!y5,!t'&!|I$\!t'>EO5S6Rg01mWS6Sp+01]!t5$fF!t7$!t#&Z!u{%!x8$Yf>O8!%Cg@FO5S6T!u[$!xB&p+01A!$>o+!sA5!$>o7!sA&!$>r<!sG&!$>u3!s>&!$>x0Q1cQ!$@71L!$@79L!$@7?L!$@76L!t=3O2S6Ufx!tb0C!uy=D!uy=D!uyCD!uy:D!uy7!sG/E!tC=E!tCCE!tC:E!tC1!vX0P!uv9fP!wN:P!wN@P!wN7P!wN7Vf0!tr0G!un=H!unCH!un:H!un=p+01I!s~CI!s~:I!s~/!uv0T!vl:T!vl:T!vl@T!vl7T!vl7W!vl2K!uQCL!uQ:L!uQ;p+01M!s[:!$J0,!u60X!v+:X!v+:X!v+@X!v+7X!v+7X!v+2O!u-:!zW-g01o8S6Y!t$,[!u3$S6Z!$Mf$6[!t[0[!u9$S6\!u<$S6]!sD39O2S6^!uB-S6_!sJ3;O2S6`!tf$S6a!sA0>O2S6b!ti$S6cO2S6dO2S6eO2S6fQ4z!u;,Q!w'%1=!sf%f0!t~$!#fd%6gf=Q6ZfGQ3~!#}7+3~Q65!vM&6Q6YQ6]Q6e!s|2!uV%h!t#07!t#,if9Q6\fGQ44!t#,44!t#3_Q6d!t#3!v9$j!t#/!$h&-!t,%kf5Q6^fGQ49!t,-9!t,3aQ6c!t,3!vt$l!u-0<!t#,mf1Q6`fGQ4;!t#-;!t#/!sv2!wQ$n!sv0@!sv,of0Q6bfGQ4>!sv->!sv-O4!s$%i2F3Q2!#p[$Fi2G3Q2!$Bp$G!$@D$!$@B'1012!#l%%!sF$4i2H3Q!#bA%H!sS+1!sS;I3Q18!s3$!$Os%n21!sS<J2Q!#U$$J!t#=!$_q3KO4S6peQ6pg01oS!#k:kf!w:$_fH!#@s%\O1f@f<f2f0OF!%:wCMQ2W!%:w4!#bc%C!#bc,C!%?y+6q!%;36!}?'0!%D_+!#aZ0Q2i!#aU%!sS&2lQ!%/d8!#^;$O!%=,DNQ2tfJ!u435D!s:&!tn:!$xB+6r!tq3~!#cH's!tt,1LfPf!%8D9!tz%!#FU%bp+01ap+01`!#FU%_!#FU+^!#`=-!uG:PQ2t!%6g2!uG$L!uG4!u2%!tu/!%-P8!t9;QQ2tfM!t911Q5D!s:&!t9%!%7\$2o!t903;Q!%+,6!uz&fp+01ep+01d!uz&c!uz,b!#XI?SQ2tfO!ta13Q5D!s:&!ta&=!x=04!x=/t!tv1EQ!%%}6!sk$G!s+$>!sV1JQ!%#84!uL&!u4$ip+01h!uL&g!uL,f!xH,J!tk08!tk/u!t;1SQ!$|U4!tc$L!sN1XQ!$z&2!ta&np+01mp+01l!ta&k!ta,j!ta,!sm%W!}H+!t%,aQ!$w^2Q5Mp+021p+020p+01o!t%&nf=Q5D!${<%!t0$mO1O1g020jS6v!x:4!sb0!x@0p+01S!#]z%!s@%S6w!x]+!t4'!s=$xffQ!t&/!sN-]Q2t!sN&Q6xfUf9O7O7!#9}'f]Q5NO2S6y!#9z-1L!uN$!sA$!#:++z!#:[/S!s_&{Q!s?2o!s?&|!s?$rQ1=Q6|O2Q6{fyQ5NQ5O!#<P$yfIQ!$=[1!#;n,1Lf=!so$f0!sL32~!#<<3f]Q5PO2S6}!u=8P!u=/~!u=3PO2S70Q!s?2o!s?&1!s?$!u=$71O2Q70fyQ5PQ5Q!u=%}fIQ!$?G1!u=4P!u=%!sL1!u=-5R!yc,f=fY!yP,fQfMfDfCfBf5f1fhfgO>O=i2K4Hfr!uI%Ki2L4P13!#rR$L!#=YDM3HG!sa%M!sSEN4Hms!sT%N!#>/DO2R!sR%O!t$7123000i2P1epB212Pi2Q3HG!#y<$Qi2R4HHP!s4%Ri2S5HSPL!#9-$Si2T4HFR!s4%T!#@b<i2U1a!sh$Ui2V2_H!sW$Vi2W4Hfr!se%W!#AIDX4HAF!sT%X!vBEY4HDI!sT%Y!sTEZ4Hms!sT%Z!vpE[2m!sR%[!vp=!sR'\2!v?&\!sR?!w?%]5Hroo!$]I$]i2^3HBI!s3$^!v<?212U!s+$>!s+$!$D`,0!$Ds%Bi2_2F!#ER$_!$DN$l!$DN$Q!$:9'4v!$D5+!$7^-5`f6!$Bv9!$6jDs!$6j372O1S7!$[/47!$[/37!$[/27!$[/1fs!$6j0!$5[-5d!u+%!$6I85]!$-I%74O2Q1vQ74!$6E35f!sh%!$5E2!$510J!$51+kf4f;!#;L$!$5%+pfv!uy55!$5:/!$50+pfw!sS3!$5>;!w;>x!t@56O1S77!w;57!w;47!w;3!$]A1!#=-%!$6N+pfz!u':fIf@f9O!#X~0a!%089a!%08>a!%08;a!%087!sc0b!%/-$78!tC5b!%/-279!sF3zO2S7:!tI7b!tI6!$%%=!ww>}!ww5;O1S7<!ww5<!ww4<!ww3;!ww8!u,+d!wG:e!v&4=!sF3!wJ:e!v#7!sa/f!xJ?f!w&&>!t%7f!t%4!$#l@!w'=!w]$!w-5?O1S7@!w-5@!w-4@!w-3?!w-Ah!uk?i!uk&A!uk7i!uk5!sb/j!wO<j!s_2!#}e@!vJAF!vJ5BO1S7C!vJ5C!vJ4C!vJ3B!vJAl!uI<m!uI2g0226!#V|Y1KQ1D!#p6'!$C;'7AMEMCPYfnp+0!#E=$!vP%Q2\Q42!u~1Q1r!vg$!vd%5kQ2wQ5lO2f>f=Q1QQ4]!$CF2Q!$C,%!$C$'!$@QV!$@5%rO2S7DQ5tQ7D!$?K&7E!saA!sV%!$zL+7!$?v:!#;n,!t6$F!s4'!$SV&O2f!#?T$9i2`7!$xG%!s7$`!uqa!u9Eg023Ug024<!v+-^O2Q10Q1:!|3$!uUG7F!&'I$!&+|%4?!#8}$!uM'!uB&!#g:%a!v%&3S7GQ7GQ5lQ5lO4!$Hz>Q!$HWD!$FO+Q!$FJ[!s+'!$F=&!u>$3Q5s!$F:%!$F+'!$EWF!s+$!$EO&!$E5/8Q5~!t&$Q5rO2Q60O2Q!$Dw8Q!$Dc;!$Df$24_O2g026<S7HO!$Dp%!$D[$^fMO1f5f1f0fQf9OY!$@cLp!#`x&I!#`x,I!#`x'!~+$!#[h22\!$8r_Nf0!#5v%K!#5v4I!$9'1!$DO-27PS7J!#`,&7K!#58%!$>j$rf1O2S7L!#Wt167g028l!td-!$DM&7!$1Q$!$Aq<!$DJNqQ5Jp+01!#_432w!$DJ&7N!vMYO!vM+L!#DR3!vJ1!v0/!$2-6!uh%M!$D[COp!$4l'!#;2%L!#;2>7IO1S7O!#:r4O!#:r3O!#:r2I!#:r8!w7Es!w7&!#ab%!v{[Q!v{+N!v{N1Lfu!$C?8!w%%O!$EnWt!uI&P!yZ12!yZ,!uZYR!uZ+O!|~5P!u];!$Ev$v!|d%Q!u`;P!$Ey;Sp!$2z'!y[&P!y[@PO1S7R!y[5R!y[4R!y[3P!y[9!w/<v!w/&R!w/14!w/cT!w/+Q!ycLEQ!$976!v{%R!$G$Fw!uC&S!uC15Q2w!$G$_Uf1!uC&R!uC:=!uC4JQ1Lfy!|$?S!$Ff3Wp!$;e'!y>&T!#H#DS!{/5SO1S7!$ym47T!yV4!$ym27S!yV8!w37y!w3&U!w317Q2w!$H$_Xf4!uP&U!w3:?!w34SQ1Lf|!w3?V!$Gf`Yf5!tc&V!tc:A!tc4XQ1Lf}!tc?W!$GL1!$=^9!xnAW!xn5UO1S7V!xn5V!xn4!$z$1Q7U!#3F8!vMR[f7!tl&X!vM:C!vM4a!#kY%A!#6e$W!vS;Z!$HR-!$H,'!sn,d!sn&B!w@?[!$H,/_p+01^p+01]!w>&\!w>E[!w>5XO1S7Y!w>5Y!w>4Y!w>3X!w>8!$Hz'!uU,k!uU&E!uU?^!$Hz/!sc,m!sc&!%hg$7Z!sf;_!$H},cp!#}a'!v;&`!v;E_!v;5[O1S7!$y'47!$y'37!$y'27[!#4C8!#=8-J!uP&H!v5?bf@O3Q!$J1$cfAQ!$Id$fQ!$I_$e!s=&!sP$!u>&b!u>3!u~$f9O7Q!$Ih$!yQ%!$Ih5fO3Q!$IL7gO3Q!$I0'h!s8$!tT%!v{%e!v{Ed!v{5]O1S7^!v{5^!v{4^!v{3]!~P9!$JJ-iO3Q6RQ!$J%$j!u-$!$J%$g!t`&g!vE7!yJ$ff>O8Q!$In4N!$Fs<N!$Bf<N!$?;BN!$<V9N!$Fs36Up!#]+$!sL-!$E`76h!tY26j!tO86l!tE/6n!$H0=R!uX=R!uXCR!uX:R!$E@1!$F]3T!tC=U!tCCU!tC:U!$F]@V!s~CV!s~:V!$D2/!$E23X!s~CY!s~:Y!$E2>Z!s[:Z!$E2,!$C_3\!s[:]!s[/YQ6[Q!$Ak1^!z&%!$AU;7J!#Fl%!$AU9^!x=%!$A<;!sf2!$A<3^!vb%!$@u;!sf2!$@u3^!uo%!$@\;!sf-!s]2>O2Q!$@C;!s],!$@C&pB012F!s+$!$@5C!s+$!$@-C!s+$!$@#C!s+$!$?y>!$?e$!#5X%i!#5X2Q1Bg02:D!#h&Y3!$@$4Mp!$4U'fIf0fAf=f4f3f1OH!#Z;LOQ2\!&M$21g02;\S7_!tW'O1!#ZG'`!#I;Xof!%=w'Fg02=6S7af2g02>OS7bQ1ag02?aS7cf2O1Q22Q!&u5'!%cX,7d!vh$O2f!#}?1!#PP-!#:G&0p+020!~i&!$]n90O5S7eQ!$<x'1kQ1tO1S7f!}r&2bQ1!#AK'!sH$t!#3+-f2Q!&_W%!&ie+1S7g!tD%!&\$-!&[L%]Q1^Q7dO2S7hO1S7i!#4Y-!&^0;!%P#0!&]x97j!#c'+7j!$D}+7k!#5e0!&]X/8O1S7l!&]P+7l!&]P$7m!#4r2!s]/2CO1S7n!s]-n!s]&o!v'%!&o63!%R60!&o-6O1S7p!#U$+!#g'&Q!&Vu7!&^&&7m!s/'oQ2j!&V^$!$G'0!#]#$Q!$E5:!s$,i2a1M!~A$a!#cjVPQ2w!$E0&!|2Z20!|2-Q7af3Q!|$$Q7cf3O1Q!{d,3!{dJ!#;O%!{H/7fQ!&Uj&S7q!{8336Q!z{+!&\@,2{Q!zh2!&]F&!z3$O3S7r!y{:!ys$O3S7s!yg<!y_$O3S7tO2Q!xr7S7uQ!&\l?7!s/+tQ30!&\U%7v!#j''w!x{,!&Pe<!t@'!xp/!#Hc$!$C1%p!$B0$Hp+01m!#Hc=f2O1!#HG3!s=%!#HK2!s<%!x<1!#523!#fuKRQ2w!&WE&!zB[2!zB25!zB,5!zB05!zBJ3!zB6!z6$!xC%!wb/1LfT!}_E!wh'!v,DSQ2w!$L]22Q!#:s5!vHY3!vH26!vH,6!vH06!vHJ4!vH/!$X,22O4S7x!sF$!#::&3:!#::@3!&Fc$!~/'!&_c-39!~/237Q!}y43Q!}k63Q!}]<!x=0!#j@$U!x=K!|w&4!vw$!zF$!|w%21!|w?6!|w96!|w86!|w4!$9/8!yg=UQ2wfQ!#j62!ygl5!yg28!yg,8!yg08!ygJ6!}10=!yS&!&bB/!#8J-?!yA+!x\+5!$3%>5!$/z$!y_2@!y_55!y_75!y_J3EQ!&VF8!s$,!wv;VQ2wf!#o-15!wv1!#ls]26f1!wv09!wv,9!wv09!wv8=!wv/1p+02!#T7&!#F'91O5S7yQ!$YU'7fQ!&cb/!x:/I!~U,!&f9,3C!wt3A!wt56!wt76!wtKJQ1LfX!#b+$z!w}?!~P&8!uo$!vm$!~P&5!~P?:!~P9:!~P8:!~P4:!#an8!yR6XQ2wfT!#o02!yR0!#o:]29f4!yR0<!yR,<!yR0<!yR8?!yR/4p+02:!x4&H!s+$!#9318O4S7{!yJ'L!yJ:M!~^59!~^?9!~^8N!yh59!yh79!yhKSQ!&[36O!~\0!wES:f5!wE0=!wE,=!wE0=!wE8A!wE/5p+02;!}qA5O5S7|!wa79O4S7}!wa'U!wa:V!~,,!$k4,3Q!wC3O!wC5:!wC7:!wCKXQ1Lf\!~,%~!wL=!~'&<!v%$!w#$!~'&9!~'?>!~'9>!~'8>!~'4>!#=U8!xyR<f7!xy0?!xy,?!xy0?!xy8C!xy/8p+02>!xyA8O5S80!xy7<O4S81Q!#Ci-!&i+$!$iZ'82!y6:[!}q5=!}q?=!}q8\!yT5=!yT7=!yTKaQ!&`04O!}o0!#wU$!v^'9p+02?!v^A9O5S83!v^7=O4S84!v^03`!#GI=3c!|d,!&l3,3_!v63]!v65>!v67>!v6KdQ1Lf`!#GB>!|_&@!v/$!yl$!|_&=!|_?B!|_9B!|_8B!|_4!$Lr8!#yi$!wi'!~A$B!wiA<O5S85!wi7@O4S86Q!{I2A!{I/7!ws9!sM%!#L>-!s>/!{P=A!{P8f!x@5A!x@7A!x@KkQ!&cT2!{N1!v]'=p+02C!v]A=O5S88!v]7AO4S89!v]03j!#Ok@B!#Ok1!&n:,3i!v53g!v55B!v57B!v5KmQ1Lfd!{O=!{M&D!v4$!yp$!{M&A!{M?F!{M9F!{M8F!{M4F!#9-8!wh&!||$E!whA@O5S8:!wh7DO4S8;Q!{G2E!{G/<!wr<E!{G:E!{G?E!{G7!s>%sO2!x?5E!x?7E!x?KsQ1Lfgf1O2S8=!xB:1cQ6P!v;7EO4S8>!v;03r!z}AF!z}2!&po,3q!z}3o!ud5F!ud7F!udKuQ!%dM2!zu0!zh$Gp+02F!zu&E!zu?J!zu9J!zu8J!zu4J!zu9!za:CO5S8?!wL7HO4S8@!wL1z!zZ&A!wO<I!wO2!&p],3y!wO3w!wO5I!wO7I!wOK{Q6!%487!tY$}Q!|}2J!|},!uF<J!|z:J!|z?J!|z:J!|z:J!uk7J!ukJ2mQ!%cY2!z:-Lp+02Kp+02J!z:&I!z:?N!z:9N!z:8N!z:4N!#>X8p!w@3M!#5?-B!wC<M!wC:M!wC?M!wC:M!wC:M!wC7M!z0K3Q!%di2!z-'!uf/N!z$FN!uc:N!uc?N!uc:N!uc:N!uc7N!ucK<Q!%eO2!y~+Pp+02Op+02N!y~&M!y~?R!y~9R!y~8R!y~4R!y~8!w8/P!w8FQ!w8:Q!w8?Q!w8:Q!w8:Q!w87Q!w8KF!$\23!ys%!u@2R!u@:R!u@?R!u@:R!u@:R!u@$S8C!uC2R!uCKKQ!%hE3!yS%Tp+02Sp+02R!yS&Q!yS?V!yS9V!yS8V!yS4V!#;g8!vp1T!vp:T!vp?T!vp:T!vp:T!y27T!vmKTQ!%jR4!vc$VfrfQfY!#WU/Y!#WU+Y!#WU/!$J/1f[fjfI!%e%BQO5!&E?/!u<$OQ1tQ7f!s1-!xM&Zp+02Yp+02X!xM&W!xM?\!xM9\!xM8\!xM4\!xM;!&En3sf1O3S8D!%2V%!&Ei%F!&Ei6p+02]p+02\p+02[!u=&Z!u=+!#qI+!u<'_!u<9_!u<8_!u<3S8Ef_!s93FO!&E#+8G!%1W&!v^%!%4>%8FO2!sH'Hp!$B[$s!%4`6!tu'^!tu9^!tu8^!tu3!%3,+!tT%!&Eq;!tD2`!tD9`!tD8`!xQ4`!xQ41O1S8IO2Q1vQ8I!&D{08J!v#+!%5[88!&\l%S8K!sh&K!%5[1!uT$!#lm6~Q2wfz!#lm0]!ud$!&`X9!&^N3!&^-8S8L!$-k$8MQ5D!uu2!%GV$!&Ee'8NfT!&Ee>}Q2wfy!$<E$8O!s=+\Q8MfX!#nZ&!x50!#dIQ_fZ!xW+7afb!#3q+b!#3q/!&JQ1O<!u7'PfQ!&e\'!tJR^fYQ7afa!tB,a!tB/O<f:f5O1!#6u/^!#8&9^!#8&>^!#8&9^!#8&9^!#8&6^!#8&6!s]0_!tj:_!tj?_!tj:_!tj:_!tj7_!tj5!#5O%bp+02ap+02!%X]%2_!#7f,!~2'd!~29d!~28d!#3P3!#7M%!t\'a!u~1!%:,-7:!u`278!uY5b!uY7b!uY6!s[/c!w'?c!w':c!w':c!tP7c!tP3!w%&fp+02ep+02!%Yd%2c!w%6h!w%9h!w%8h!w%:!%:l-7>!uF5f!uF:f!uF7f!uF4!sY/g!vQ:g!t1:g!t17g!t11!vO&jp+02ip+02!%Zg%2g!vO6l!vO9l!vO8l!zR@7A!u>5j!u>:j!u>7j!u>2!sW/k!so:k!so7k!so/!v,&np+02mp+02!%\3%2k!v,6p!v,9p!v,8p!}YCm!u':n!u'7n!u'0!sU/o!sU7o!sU,!uX%32p+031p+030!uX&o!uX6t!uX9t!uX8t!uXCq!ti7r!ti-7afw!#9p+w!#9p-Q1B!sW$!'@9$@p+034!%Q#$qQ1?O1S8QO3O1S8Rg02A9S8Sp+037p+01Tfrfzf2p+01LfHf1Q!sB,35!sG$!st%zp+033!sM%1f0O9O9i2b2H!'@&$!'-:$3Q1=Q8R!tV+frf1O1Q!tK%!#JZ,3g02BX!s~%q!+;I-!|{$!#Dp$[!s@1O3fZ!#al3v!$-f%!vL'w!%{N9w!%{N9w!%{N?w!%{N6w!$e93!yH%:p+039p+038!yH%37!yH6|!yH9|!yH8|!yHCy!ue:z!ue:z!ue@z!ue7z!ue3g02D0p,!&`Jk5AMSETf{p+03<fwf7Q7kQ42fMfkQ5kQ7r!%Cn$5!%>>~!%>>Ky!%>'r5~!%={]3Q!%=l2IfEfAf=f1OO!$U;L}!#JX%8L!$Ya+8L!&[E+y!$_,1Q7k!$D@^3>!#I/$9g02EGS8T!$?D,1r!#5%%5O2!$D//!zM'!+3k'^!+=5,^!tz$!{o-!%>C2FZS8U!$S>&8V!su&3;!$f'%@!$vK82fg02H5!w|%O2S8Wg02HUS8!'Ck$a!#4L+7hO4Q2fQ8WQ!sC+22Q42!wg%7HO4Q2gQ8WO1O3O3S8Yfy!%1_-O!%?,]~Q8M!#Oz21Q7r!$ca&8Z!wlY?!wl%:Q!wg+:!wgI!'X$+8[!wS&!w9/!%%$68Yfz!v-?!#6a%?!yT$p+03=!#6a%<!#6a4p!&Wu&!#6d3!s@&!#6g4!s?&!#6j8!wHDp+01AQ8Mf|!wK%!w7[A!w7%<!w7,<!w7>!vz8!{5%C!{598Yf|!w'9!uXGBQ8Mf}!y}12!y},!uiY!#Tq%=!ui,=!yzG2!#;=0!u{/6!u{'D!u{<}!u{7!yx&C!td$!wT$!yx&@!yx9F!yx<F!yx;F!yx;!w=?DQ8Mp!&gg44!w@cD!w@%?!w@,?!w@G4!w@=3EQ!%0768Yp!&h<2O2!ug>E!ug&A!ug15Q7r!$R5^3Ef1Q7af@!ug,@!ug9!%eT05!ug>!%0Z&G!z%;p!%7M%!#X013Gp+03F!td$!y|&D!y|9J!y|<J!y|;J!y|:!w5:G!w5&!&iO17Q7r!$Op^3Hf4Q7afC!w5,C!w59?!w508!w5>S!w5&J!w5?D!%@N+O!$MZV3If5Q7afD!u/,D!u/9A!u/09!u/>X!u/&K!u/?E!%@r&!y<+Kp+03J!tb$!y<&H!y<9N!y<<N!y<;N!#4::!vLRKf7Q7afF!vL,F!vL9C!vL0<!vL>!%@n&N!vL?H!%@k&O!$H>-!t,'=!t,>!%A,&O!t,?I!%A,$!wQ+Op+03Np+03!%X+%3L!wQ9R!wQ<R!wQ;R!wQ:!$Ew%!uJ'@!uJ>!%@z&R!uJ?L!%@z$O!#X]0A!s}>!%A<&S!s}?Mf=!#[_+3Sp+03Rp+03!%Tp%3P!vG9V!vG<V!vG;V!#RlBC!uB>s!uB&V!uB?Pf!%5G'!sc0u!sc&W!sc?QfA!#\+'Wp+03Vp+03!%QW%3T!u}9Z!u}<Z!u};Z!#8/:!u$-1LfIf1O2!u-&Y!u-?TfD!%Cs'UfE!%Cs$3Z!%Cs$3Y!s=&fTQ7afT!~F,T!~F2fjf=!%Ct'Ep+01A!%Ct0E!s}$O3Q6RO!$J[/Fp+03[O!&e=<FO5!vv&\!sQ$!tn%!vv%Y!vv9_!vv<_!vv;_!yu;!tu&!t=$]!tu>IO5!$%H$3^!wn$fJ!#s3$Y!vS,Y!vS3wfofB!$%5BJO5!}j/!t{$!%DE<_!%@N<_!%>NB_!%=<9_!%DE4Vp+01C!sL0a!tc=b!tc=b!tcCb!tc:b!tc4!s_2c!tC=c!tCCc!tC:c!%Dm2!%BR2e!tC=f!tCCf!tC:f!%Dm@g!s~Cg!s~:g!%Dm0!%C:2i!s~Cj!s~:j!%Dm>k!s[:k!%D8,!sY-f\!#cj9\!#cj9\!#cj?!%E^6f\!y`3O2!v%2m!u':n!%F=0!sx+!}V%S8\!u-5!}V%S8]!&bn$8^!sD39O2S8_!u7-S8`!sJ3;O2S8a!t^$S8b!sA0>O2S8c!ta$S8dO2S8eO2S8fO2!&H`1!vu$6gf=Q8\!%G~48U!v%&6Q6YQ8^Q8!%Hf0o!%G~,8]!%G~4!sf2`Q8e!sf3!%G~'8_!%G~4!sf2bQ8d!sf3!%G~'8a!%G~4!sf-!s]2!%G~'8c!%G~4!s],!%G~~!%G~g!#or2OO4S8geQ8gQ7af[!#9l+[!#9l1Q1B!%HD$I5S8hQ!'LF%uf1O1O2i2c1h!tJ$ci2d1s!s1$dQ1BQ8h!y~$aQ1uQ7!+4{$2O1!s_'3pB112c!s+$!wp%!sO&!#4o$!#td&!s4$!#tg+S8iO2S8jO1S8!'Jj$!$5E%f0O2Q1vf0!$51%i2e1z!tZ$eS8l!t-+!su'!s913_!s9$p+03Sfx!tr$!%KE$3!%_V3O1g02JC!t|&4sQ4sg02K[Q4t!sV7:O6Q8kf0!uK%8i!&QM$uQ7aQ8j!w8+Q8j!w90S8mO2O1f0!sK$m!s[%!$7~'!w?&Q!,;m$1O!,:5&ei2f3PL!+2_$f!sW00!sW-0!sW+!{O0!$,h%6mf_Q8Cf:Q7s!{O,7s!|-/!#3D'RQ!%F_+!sr/!$+u%1!&Uc+7pO!&UY%f_Q1LfS!sH$f;Q7t!t4-t!t48SQ7o!#zp%g02M;!#sRkfTp+03ep+03dfPf3fHfDf7f6f4f1f0f2OK!#jtLVQ7k!%0321Q6q!#_[_ff0g02NRS8ng02OhS8of5Q1rO2!'@G0!%4]-3!$3Y&!%>h,2QQ!%D#7!,$q31X!s/'MQ15Q4:!#pC+4:!#r?$!sF0=!sF-=!sF68!sF-8!sF&h!%J~%!%K+8!%/T@!yY$!%JwWWQ7rf!%z^11Q5D!#o\'p!wiYgf0Q8nQ8of6!w_Ch!w_6o!w_9!+~E4n!s/&4;!s/'>!s/'9!vr2S8q!#ti'r!vx,1LfYf!%?-A!v~1!#M[%g!zI$!|9$!#M[%d!#M[8j!#M[;j!#M[:j!#pT[fYQ7rf!%{k%!x+[i!x++8!x+Cj!x+;!w&/!%0q@!v|'!uQDZQ7rfV!#pJ2!zk+!ubYj!ub+9!ubCk!ub/!%GU$35!ub06;Q!%//>O!%Ef/3k!tN$!w7$!yX&h!yX9n!yX<n!yX;n!#p4Rf\Q7r!$J8%!#p-,!v|bl!v|+;!v|Cm!y`0=!sL$t!y`1EQ!+h96!s$,!uQ;]Q7r!&n-&!#op+5D!#op_mf1!uQ&<!uQ1!%BY33n!uQ&!%B=,!&tl$!uQ,J!%/3@!yG%o!ss$!tK$!yG&l!yG822!yG;22!yG:22!#oWLf_Q7rf[!#oQ25D!#oQ^40f4!vn&?!vn1!%?u34!#QD&H!vt${!sL$u!vn1SQ!+i24!y?1!tnS1f5!tn&@!tn1!%=F342!x^&|!s+$}!x^$L!tn1X!%+A>!x\$43!sq$!tI$!x\%40!x\96!x\<6!x\;6!#nwh43f7!v3&B!v31!%:X345!v3%!%:<$!%:$$3Z!v31a!'dW3!wy1!%7v44!%Q<%!%7Z$!%7F$82!s|1dQ!%#s;!w/%7!so$!tr$!w/&4!w/9:!w/<:!w/;:!#nU@!%5N,49!uA&5!s+$!#LI$!#Ic&@!$o?+!uS1kQ1Lfj!#@O<!t4/=p+04!%IA%!%2a$!%2M$87!sz1m!$|>:!vM%;!sm$!u$$!vM&8!vM9>!vM<>!vM;>!#gdA?p+0!#\+$cQ!%02$!%/v$!vG+D!vG;sQ1Lfn!vG;!yt$P!sv$>!s+$<!sd1u!$x?8!v/%!tc$>p+04!$5f%4!$5f82!$5f;2!$5f:2!$5f:!%'D$!%'0$!us+H!us;{Q!&Sd2!uk'!%%V$8A!sV02m!$t/6!uc%Cp+04!s0$!$1Q%4!$1Q82!$1Q;2!$1Q:2!$1Q:6!+{@0L!u];3Q!&L]2!u[%8B!sN1<!$pR4!uS%Gp+04Fp+04!$,$%4!$,$82!$,$;2!$,$:2J!#vvBO!uM;FQ!'\&4Sp+04IfufMfX!#7$%X!t<$O1fZfmfE!#otBMO5p+02_!#8ASJp+02gp+02NO<Q1cg02QAS8sQ2L!%yQ9!s+/!s//!s%$!+&&+!s$%S8t!s,%uO!$j<3v!%zZ;!sT7w!t]=!s/$8t!sZ3!s^%xg02RB!v#>O6S8y!vM1Q1!v0$hp+02OO;!v5%SSS8z!v{QK!sl$g02TdS8{!st%1g02V>S8|!s5&!#a5$!s0$1~!s0&O!$1v'aQ!%S&$OO1Q!,j^+!#jZ'aQ1_!sd+_!sE-!sB%e!sB+!,vu&!#rt+!sd-P!sd1f0Q!xn%8vQ8wQ8xQ!v>:jp+02Q!v>$Q!v9SNp+02kQ!v4%RO1Q!v/%R!v/+R!v/+R!v/7R!v/AR!v/>R!v/9!u:UOp+02l!u:&S!u:+S!u:+S!u:+S!u:7S!u:AS!u:>S!u:5!sb0T!xA5!uSRQp+02n!uS&U!uS+U!uS+U!uS+U!uS7V!uSAV!uS>V!uS7!t+1W!t+AW!t+>W!t+3!s`0X!vW4!tE/Y!tEAZ!tE>Z!tE5!sc1[!sc>[!sc1!s^0\!u$:!sD%]!s|>^!s|1f1i2g3_H!#W}$gi2h2E!#o[$h!#rA1!+ml,!#qM$i2i3_H!'6Q$i!sS61!sS1j3_H!s3%j!sSC!s+$V!#ru'!sL6!%'~&!ui+N!ui24zQ1BQ8oQ7a!#q0$2O!#q0-!#7'$!$fq&S8}!#np,}O1!#s'1rO2S8~Q1B!#?J%Mp+04Lp+04K!#?J%J!#?J1!#nJ$!#?B-f0!#?:1f!+G@00S90O1O6i2k1d!uw$kQ51!sw$G!u#'1B!%+<'9!+n>&kp+01`Q8~g02WVS91!ub%!v&+f0O3S92!%+w98~!tv3Q8~!#A328!+p6-!'9\'!th+P!th&!%&}3!uG$1O1S9!{`$vQ93!%'g-!u0'!wj-P!wj0P!wj094!wj,94!wj895Q!uv%P!uv-1O!+fc?!u}$95!u}495!u}395!u}2!uS&6!uS&6!%,R'M!#;3&!y@&!y;&KfUQ5DfQ!#Ef2!ux/Q!ux0Q!ux17!ux-7!ux98!u?58!u?48!u?3Q!'Oh8!u0,!#[o/p+040!&eb$!s@&S99!#\4'!uZ'!s=$:p+03D!t,0!sQ,p+02nQ2wp+02j!sW&;Q!sZ$2!'PG09;!sZ/M!$N$$2!'][$S9<!sZ%1`!sZ1<!ta+}Q7r!$eR&9:fufMO7!s$%!#x''f}!'P,$9=Q1!'Nh14M!'Q#09>!#xa-2!sD%S9?Q!s?2n!s?&@!s?24!'Qw$S9A!s?3L!s?&B!s?$rQ1=Q9BO2Q9Ap+03W!'Q\,9@p+02Z!'Q92!&L:$S9C!sK%?p+01h!sK4v!sK%D!sK%=fe!sH3!#zJ-LfU!'RN$4!sL4q!sL+!vd/PO2S9E!vd8!'RN-9F!vd3!s_$GQ!s?2n!s?&H!s?24!'SF$S9I!s?3L!s?&J!s?$!vd%JO2Q9I!vd&!'S''9H!vd&!'R`0!vd'K!sK%G!vd&!sK2!vd&L!sK%Efe!sH3!vd4P!vd%!sL2!vd,5R!#3>+fUfQ!#O{%!&c5$O1!$nQ'3f9!',E$O>O=pB!'L_-!#8y'92O6i2l4Ehs!$oZ$li2m4HHP!$pa$mi2n4Hfr!+jO$ni2o5P13'!'TZ$o!$1,Bi2p3HG!sb%p!sSEq5HSPL!sU%q!sUEr4HFR!sT%r!sTEs4HA!+lf%s!sTEt4HDI!sT%t!sTEu4Hms!sT%u!$3kBi2v2M!sR%v!t$7!'Rq0w2!uX&w!sR?!'Rq$x2B!$t_$xi2y2B8!s2$yi2z4Hla4!s4$zi2{2X!s2%{i2|3HG!s3%|i2}4HHP!s4%}i2~!wR$!#B@$~i304HFR!s4$30!#Bt11!#BN1Ui314Hag!sT%1i324Hfr!s4%2!vjD333R42!sS$3!sSE44HAF!t%%4!sTE54HDI!sT%5!sTE64Hms!sT%6!xCD372M!sR%7!xCD382!vi&8!xCC!sX$Vi393G3!v3%9!u/?2!t,$:4HRW3pB213:i3;2G!s2%;i3<2X!s2%<i3=2A9!sx$=i3>2A8!s2$>!v5E?2A1!sR$?!v3E@3A1!u,%@!t#EA3A1!t$%A!sSEB3A1!s3$3B!v/BUi3C4HDI!uo%C!s:$Np!#5c/Ff0O6i3D2E!sK%Di3E2F3!t,$Ef0O1Q7f!'[J%!%Or4!+xd0!%N4-!%Mv&!'[X0f^!%JT-!%KA&!'Yv:!%P4$O1S9M!#Dl%M!%K@38NfT!'Yu6!%IA/5D!%IA58PfQQ2k!%G~ZfaO<!'m_%`p+02_!s>$!#D9$2]f^Q5DfZQ2Ifb!#Dh;!sU,!#Dh22B!#Dh$!s@&S9N!uD+!t#'!s=$Op+01V!#CX0N!sn-1@Q2wf{!#C[%Ofwf1!#CW/!sI%!#B-$P!#?t32_!#CZ1Q!#?[/B!s_&RQ!s?2^!s?&S!s?$!#?B$SO2Q9Rp+01i!#C$-PfkQ5NQ!#Bj%1Lf!sb%f9!s<$D!#An/!t{&PO2S9T!t{8!#Aq/U!t{3!s_$VQ!s?2^!s?&W!s?$!t{%WO2Q9V!t{&!#A?+TfkQ5PQ!#A%%!t{%P!t{%PQ!#@r%!'l|$!y$%f^fZfbf0fNfJfFf8fBf>f5O1f3f2!#?|&!}K>!}E%!}?,n200112d01021112P1112<!sY$di3F4HHP!}y%!$J\$Ki3G2T!~#%G!#4]DH3T1!sS%!$JoH!'n=D3I5HSPL!s{%I!sUEJ4HF!'n@$3J!sTEK4HA!#4U%K!u#G3C!uMH!'p6D3L2M!tF%L!#;4B!s+$O!#;-Bi3M2X2!x$$M!s8$Q!s+$!-BV$S!s+$!'pC=!sR$U!sL$V!s+$!'p0C!s+$X!v+HY!sLH!'opC!s+$[!vLH!'odD3N3X!zh&Ni3O3X!#<T%O!unCi3P3X!#<T%P!ywEQ2X!sR%Q!uU?!wC+]!s+$!'q7CQ2Bfzfy!+|U'!#X3'!'p3A75O1S9X!#W_4X!#W_3!'3z1Q7!&a[1fv!#ZA36!'wz$!'rw<!uS$_!#44B!sk7D!sk+A!sk$C!skE!#C}$R2G!xG%R!wr?2124Q2BfgfffeQ2HfdQ!,ta$cO1!uO$i3S4Hfr!x9%Si3T2Sx!s2$T!~HEU2S!s^%U!sREV3S!#Bs%V!yrEW2S5!sR$W!sREX3HG!tT%!}jI>!tzEY2R!sx%Y!||C!wS'Z3Hsp!sY$Z!wTCi3[3HHIpB213[i3\3HKF!s3$\i3]4HFRK!s4$!|>%?!s+$@i3^3Hla!t/$^i3_4Htsb!s4$_i3`3Ht!sA%`i3a3HRW!s3$ai3b3P!~h&bi3c3P!~;&ci3d2HG!s2$di3e3HH!u?$3ei3f4HSPL!s4$fi3g3HFR!s3$gi3h3HAF!s3$hi3i3HDI!s3$ii3j1X!s1$j!t|$;!s+$1i3k2m!t?%ki3l5regs!xo%lo").
Qed.

End Walk.
End FXG.
