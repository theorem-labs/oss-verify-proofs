(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the mid part as one piece: +0xc5c -> +0xf8c against the state deflate_stored_mid hands to deflate_stored_fin (MIDSA): without the slide (DStA6a_O.m1aA / m1bA) or with it (m1sA, DeflStWinF6a.call_amcww6aF, DStA6a_P.m2A, DStA6a_M.u3_postA), then the read (DStA6a_R.mid_readA). U: DeflStored6u_A.mid_run. Kit: DStA6a_1's (               ). *)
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
Ltac2 kr_t_DStA6a_T () := KReplay.lz_vm "#$+lI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DStA6a_1?DSTORED_FRAME6a!t'p<!t',6a!vF25Logic3and00C9!tCT2E17BitsLib2BR!u+g6Segs6a8s6a_segs!{F>Z!zyI1!xirFdC56Stdlib6ZArith6BinInt1Z3mulC!{mr>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9x;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8_hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Bwh!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LiB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#IC:1!#W$;:comparison!t2>7!sL%eK!#Wo@1I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#[A<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#c<-!sF81!t@A=!t@0C!zI<4find!vgE3!#Nrqapart_ij!tg6;ZifyClasses;rew_iff_rev!#?b2Peano2lt!siB5mkrelI!#M/?0!#6==6inj_lt!y_I5!#R}YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#c%X3D6S@!#FI,_free:zr_!#>#$sK!tAA1!#E1_Acells_write_other!#3sE5!sJF3!#8uA!#3F6!#8u:2!xnD5Psatz06!sOK!tLO!#6-E5!sIE7!{&I!#8:F6!#`>8or!#9@7!uv85!sOK7!#BtaA!#T4,!#Ac%!swa8zsl_SIZE!#L|78eq_ind_r!sD86!sD%!#`V<to_na!#KLs9!#KL$p!#Fa[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#SJZ7RomRead<wr_ok_!#c6^!sq':!sq%reflC!#y^?;bv_unsigned!#I\qrom!sL%!#VZa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[%s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!vHe!#|;&T3FXG4Walk=!z#%!#jf$A!xD`=!#\o$!zy'!#o-UStoreOk<!tb&grows".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored3 ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a DeflStWinF6a DStA6a_4 DStA6a_6 DStA6a_J DStA6a_L DStA6a_M DStA6a_O DStA6a_P DStA6a_R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6A Require Import K34A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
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
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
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
  ltac2:(KReplay.run1z (kr_t_DStA6a_T ()) [] "#'`4p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007iS1Af4f3f2O<g009CS1Bg009^S1Cg00:_S1Dg00<3S1E!uR5<QS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=6S1M!vP:Q1@O6S1N!vu1g00>GS1Og00>dS1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@CS1S!wiFQ1@Q1Af5f4g00ATS1Tf3!xR$BnS1U!s2&DFS1V!s2&E^S1Wf3O1O?!t8%G6S1XQ!y;$GPS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HjS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JGS1[g00JcS1\!u,&AO2S1]f3O2Q!sB$K@S1^!u<$K]S1_g00L=S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00L]S1af8g00M_S1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00Nc!uEC5flushp,2ra!uR-p,2HHO<g00P:!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QSS1cQ1Df@g00RVS1dp,1pO!#5}$!#4k$S^S1eg00T=S1f!s8$T\S1g!vA$Tf?O1!ua$UnS1h!s:/O7!w&$!t'+W@S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9XFS1l!t#'jQ!se,V!se1V!se-g00YLS1m!sj'ZWS1n!sj%!vm&1SQ1W!sX$6!sV%[]S1o!sV$!sH$!sD'4!sD%\fS1p!sA23!sA%^BS1q!x#MAf@!sg'<g00_WS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`iS1sf[O1Q1B!sn%!s3&g00b@S1tg00cGS1u!tyBWfZO1O8f\f[O!#Lw%dYS1vf[Q!#\}'@O2S1wQ1@O3Q19g00e]S1xQ1XQ1;!u4%f0O1g00f6S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fXS1}g00gfS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i?S21!s`+O2O1S22g00jZS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l7S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lU!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00n0S2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nMS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00niS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1106S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/1<S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012AS2{!$AW3!$G;<!$H:42!#9C,5O1S2|!#944S2}O6!uH1Q1R!tu&g!tu&e!tu%dO3S2~p+01f!$BpN2}!tk92RO1S30O1S3!t_/32!tL&h!tL533Q2~Q1T!tR%1Q1U!s0+V!s0+W!s0&O?S3!#r0$!#B^$Y!sH+!$>V8!sE+!$>Y5!sB+!$>\0S35O2g012\!#?qS2}Q32p,2HH!w0$!t/$!ud$!ub$p+01`g0146S36!#A=2f!vH$2S37O1S38!#;#&_Q37!s>%9Q!s[&:!v^%2S3:O1S3;!sQ-!s7$<O2S3=Q36Q25O1S3>!sG&26O2S3?g014[S3@Q1jQ2NO2S3AQ!#?=%jO2S3!#E9'NO2!s?&2OO2!#^H$S3C!s/'D!tF'!s\$Eg015CS3Fg015_S3G!t,%f1O3pB0000i212HapB0121S3HQ3EQ3F!t9'!t-+pB1!sF$If1g016CS3Jg016]g017C!t<'O2Q3BeS3KO1S3LQ3C!x=$=g017dS3Mg018DS3NO1Q1>Q3NO1g0190S3O!sK%9NS3PQ1=f!xZ$Q!t8$9lS3RQ1=O1O4S3Sg01:JS3T!s8$g01:hS3Ug01;LS3V!s;'<7S3Wg01<VS3XQ3Xg01=6S3Yg01=VS3ZQ!sQ&Q3WQ!sG$Q!sB$>:S3[!tX%>eS3\!s1%?HS3]!u>$3O2S3^g01?kS3_Q1=Q3!tw$`O3S3ag01@NS3bQ!sT&!#D{%2S3cO4g01A5S3dO7Q1yQ3XO1Q!tU9Q!tP$Q!tK$Q3^Q!t6%2}O2S3eO3S3fQ3bQ3cO4Q3dO7S3gO8g01AU!ss,YO2S3hg01B7f0f2Q!wo$BiS3ig01CIS3jO2Q1XQ!s6%if0f!w~$jO3dg01DU!t?$9f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__x2!s4$6!x|%Q1[Q1\f0!v\$f!#E0&\f1!u]$f2!z005!s+$6f0p+01l!~&$p!#7i$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!tg%!#3G&O2S3l!~@&eQ38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!{c-!x7$MQ!{\/Q!{W$Q3Qf1Q!{W%!yq$mO4Q!{@&Q3U!y49!yK>g01E4S3n!yP'cO3S3oQ!zP,F!zP+p!yU+q!zN,qO8Q3hQ3k!xX%!xL%!xC%!x;%!x3%i2=4__x3!s4$=!uZ,!$Nn$0f!t/$r!yj$!s9%1f2O2!uX%s!xH5!s+$=f0!#<E%_!#6G+kO2O1S3t!xh%+01`O!x8%7!x8%!xD/!x;%!x2%!x&%OCQ2{Q34Q35Q2{!$84$Q2~!$H1D!#8A&!$H4+!s8+!$?Z,!sq$!$@=8!sg4!s8,O7S3u!sj1!$9l8!sj4V!sj0v!sj$m!sj'!$4c5!sU'6S3w!sS$o!sS%!sJ$!sF-4S3x!sF$p!sC63S3y!sC$q!#?_I32Q!#>r%!sj+<S3z!#q-,!s=&!#?1A5S3{O2S3|O2S3!}/$~O2S40O2S41O2g01EWS42!#>D]Q1fQ1kg01FnS43g01GYS44!s<%O2Q3Bg01H1S45g01HVS46Q1=Q44Q1_Q2Ug01I5S47Q1fQ29Q3JQ1=Q29O2S48!x4$j!s:&1jO2S49O<!#35G!#3+3!#;>$!~r,!#9$?_!tS,:g01IWS4;!s<&!tU%<!~S&!~C;Q3Bf0!|oN4Q43!v1$k!$V`&!s%2kO1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4C!#@X$!#[?+4O1S4DO1S4EO2S4FQ45Q!wC1Q47!w&&49Q4CQ4E!w3&!sX%G!w3~!w3+4<Q!v{+!tE%H!v{C4F!v{QO@g01J>S4Ig01KES4Jg01Ka!x=$=O2S4KQ1fg01LAQ2}!{c%2sp!{h1O6S4Lg01MTS4M!s`%Q29Q29O4S4NO4S4OQ4JQ4KQ1kQ4LQ4NO4!|l$N4S4PQ1Dp!#J6$!#61Fg!#613!s8$p!#H7/UQ!#H,4g!#H,%4QO1S4R!#GZ+!s7%SO2S4T!#H0/fO2S4UO1S4V!sT-U!sl%W!|m~!uw'O2S4XQ3bQ4X!xeC1[!vT,!sc'!xwCS4Y!xz/S4ZQ4RQ4TQ4VQ!uV=p-0Q!#?Q6PQ1=f!u%$[!#?DAg01OCS4\!#?`SQ4:!{v$^!v+&g01OgS4]!sX7f3O6S4^!#G/J4:Q3b!t$,S4_!#@4Bi2>4__p!#EW$>!v4&1B!#MG$f0!#EI+29!v5%`!#?{3>f0Q2X!{^+fMO3!wxA!wu/!wrC@!#5D&7O1S4aO2S4bQ!#OB'4a!#OB+JQ1j!s7$S4c!#OM'4d!s/'e!#Nh%!#O8$4a!#O8+!#O2%4f!#O2/!sk,!#O2%4gQ3LQ4df4Q3KO1S4h!y],1!#Nv%PKS4iQ3Ng01PkS4jg01QWS4k!sD%R@S4l!sR$kO2S4mQ!s?$Q!s:&!$hB%2S4n!s9'!}q$oO3S4pO3S4qg01RiS4rO2!zw'O3S4s!#GO2!s+%mf2!}k'O4f!}w+O4S4t!#G_B!{<:!zb:5O6S4u!~pB!#H7%g01SUS4v!uo$<!#H:&4O2S4wO3S4xO3Q3bg01T8S4y!sL&11Q2M!uc%z!{A&O7S4{!{{,!#IvTQ3cg01T[S4|Q4x!#4G&!#P}H!#JS&!u=&XQ3cO3O3S4}Q3bQ!u,,8O3S4~!}C'50O8!#JSH!#JK$!}I1!s%%Bf3!#JY&!#nc$f!#yj$!#mm%51!#[[$f!$6=%f3O2S52O!s['!s=%!#6X$f!$sI$!{N0!#K47!~C,V!#]4+!#:l-21!#:l$!~_'PfqO6!~a%i2?!#Pd$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/OL!}D0!{{;!#PX&!|%/!|5:!|2Z!yPAe!#Po,5O2S53!z8'!|j:4O6S54!zX/!{QW\Q1=Q53Q3`!|m$!#8p+!s}+4_!z[P>S55!zX-!#76$}f1!#W8$!#WI%2!#[8$56!#9:,2!z+B>S57f0Q2P!#Wc'mfUp+01bO!#WO$!#9LGS58!yFB4bQ4eQ4fQ!#7}&Q!#7v3!y[6Qf!#6c33!yT-!s2-!yV\!#6GC!yS$4DO2S59Q3bQ!#5i,!y;aoQ3bQ59!#5aP!s[$!#5:'!#57VS5:!#5:6f!#5'&Q3s!#4l&!#4}$;!#4bKS5!$'N&}!ye$O2S5=!#Y14oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5>!z;B1=!s%34iQ3NQ4j!#>Q/4?O2S5?!s:1>O2S5@!s:'mQ4nO3S5AO3S5BO3S5CQ4rO2!sw3!sl3=O2S5DQ4oO3S5EO3Q!#?;15FO3!#6@8PQ1=f4O2S5Gf2!s5&5O2S5H!#6=$!sL%!{m%f3!s\06O2S5If6!|4/S5JO4S5K!#H;DUBS5L!{=V!#=C$!#gH$!|J$2SO2S5MQ3eO3S5N!s-$!#G]05O!#>?P!#@V'GO2S5PO3S5QO3S5R!|`$N!#@A+5S!#@AaQ4|Q5Q!}Y4U!v6\pQ4wO3S5T!ty$M!ux+U!#9gfM!#9g+!#dr'5V!t$+!x=W!#BA$!su+!sSA!uL%!xF-W!#4Q$S5X!#4XPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%!#i<,!s%'g01UfS5Y!#4s$Q1\f5!#j=$5Z!#l1$0!#fz'!#CZ&4O2O2Q5Z!#CZ$[!#CZ1!||$\!#CZ'4!s7%]f7O2S5!$49$\f8!#<j%_!sD%`Q!tO'f4!#D2-5O2O2f6!tP+6!sl%a!~@%b!#6e3!#6qBA!s+$B!s+$C!#hu'!#Dc'!#hm%!#XY/m!#Dk06fmp+01`p+01aO:!#7/,!#[E<@i2D1A!s3$DQ2{Q3uQ41Q!#cxc4=!#`B&fQ4=!#Px'!#_b%!$:Z$5cO2S5d!#__9fQ29Q48Q4=Q5c!#__%!sX%e!#__~!#__':!#__+!tE%f!|F+!#Yx95d!#c\W4=Q!#b|&5c!#`s$5g!v39!v&%5e!#bl%!#ba~!#ba+5fQ4;Q!#bVD5g!#bVRQ4IQ!#aO'4=!#aO+Q!#aJ-!#ob<g!#ob3!#a@5Q!#LlF!#e{c3bQ!#imD1[!u;$j!#`#D!vH/S5h!#_|]!#_rC!#Gs;_Q!#^{/!#^ND!#Ej&i!#^I+!#L#$!#^I&!#^?6S5jf0Q2\!xV+fI!#^Bm!#KqG!#Dn1!#\J%g01V@S5!s1'i!sT$jO2S5lQ4nO3Q4oO3!#D+5m!wA,!#[rD{!#@be4w!#K=P!#B_4!#Yx$5n!#KV/S5o!#Yjc!#YJ+f3!#Y?,5!#Y3NS5pf0Q2Z!#Y64U!#Y6,!yS'Lfm!#KH`Q58Q!#KKd!#JR'!yV$Q5lQ5@O3Q5A!yI,5FO3S5q!yD+!#I>CQ!#G$hP!xN+r!suC!#FHD!#Eha!z1%!#Eh+!#E;+s!z:VA!#E'$!#D{:Q!#D<+f5O3Q5^Q!#Cb05\!#CV%!#CCbS5t!#CFCU!#CF,!z{'6fi!#CFT!s-$!#CA$vQ40!#CAe>!#CA,>!#CA+QO2S5u!#C4B>Q1Q!$#z&!sX$v!#C4~!#C46!tE%w!#@=Cu!#C4X>!#C4'1Q!#C4%x!#C49!v&$5v!#C4~!#C44w!#C4Ix!#C4`>!#C49!$3+<g!$3+3!#C45MQ!#@|HQ5iQ!#>x$a!tB+fE!#>x~!#>x5!#>&,!#[-/!#Z`%2Q3m!#j6g!#c^B!#X{$!#cSM!#8I,!#=|XQ!#='$^!$M&+!xY/!#='&!w^'Hfi!#='~!#=';!#<L,!#o045Hf4!#o0;5J!wsE!#;79!#^?T53O3!#[1$!#^-,!#>%f3!#DG2!#<Ee!#:y,Z!#:y9V!#:y,!xq'6fe!#:y_wQ3~!#:ye@!#:y,@!#W</GO1S5yO2S5z!#;%B@Q5y!#W7&!sX${!#W7~!#W77!tE$|!#82Cz!#;%X@!#W7+y!#;%%}!#;%9!v&$5{!#;%~!#;%4|!#;%I}!#;%`@!$9`/WR!#;'+!$FE9g!$]#$!#:l+I!$Fy$!s\DO6e!#;;P!st,f=!#;;O2fe!#;?_!#V]l^!#5}I!$D]%gO2O3S5~!#;0;!yH@~!#vi1!#WoF!#Wl'f1!#h2'2gO2S60!#v]&!$PE%!s=$!$4d2!$7G,f!wt,@!wt0!#;OT1!$tN/g01XcS61O2S6!tO%eQ5!$a-%!zH$!s7$>!s\%!s7$Q3<O2S63!sS&!#<@L!#R?'5B!#u|8@Q!#uc5O3S64!#A[B!#<}$G!#<}-S65O4S66f1Q!$VkF!#u3h30O2S67!#u3$68!#u34!y{G68!#=Yi!tm%cQ3pO3S69!t&$7!#=g2!#sg\67!#sg+c!#>f3!#TzV~!sr1!sS@!uF%!vw+!#UL$!#@$TQ!#Ct/!#s,,3!#s,$6:!s-&;!#s0&60Q6:!}r'5;f4!$0@'5!$`t$3O2!#Uj+3!~8$!sK'5]!$7^$!#UkL!#Aa&!#AW'!~e'6!#AC,7!~o-!#7_<!tb%6!#ME$!uB&3!%$K,O2eO>!sR$!#Ag$xQ3}!#AgeB!#Ag,B!#Ag/5O1S6<O2S6=!#AgBBQ6<!#Ag%!sX%>!#Ag~!#Ag6!tE%?!#>pB6=!#AgXB!#Ag'6<!#Ag$6@!#Ag9!v&$6>!#Ag~!#Ag36?!#AgH6@!#Ag`B!#Ag/YkQ1}Q20Q1}!$a|%!$we$i!$we%!#Ad&O3!%-O-!$Tg6f0O2S6A!#V:$!s3%BO7i2E1!$rk$Eg01ZI!%>j'!#B3&1S6C!tK+!tH%!t7=6AQ6BO7!sv%p+01EQ20f[O6!se,h!se>2q!#X$%2!tm$DO7!#Xd+i!s^A6!sK$!$x7$f0!$Vv5h!$Vv%6EO1S6!$M;&1_Q6E!s>%G!$Vs/gO2S6HO1S6I!sQ-H!sQ%JQ!$Ta0Q6FQ6GQ6IQ6J!#EMDr!u@,f9!#ENO!t5A!#YcC!{e4S!#EMY54!#;cAo!|9$!#E7550!$C&N!$C#-f!~x$3r!#Dd2!$+z,2!$J-4!#9G0>f0Q2pQ2q!wH-<!$m|/!#DzT!xiH5Q!$DC2nfVp+01c!$DCN!xnYQ5:Q5<f0Q!$>x520!$>x&1fYp+01e!#\Qa!tpA!#\H1!#FS9!$=-$!#\6,!$=%85Hf5!#Fj-K!$F2F!#\]Zo!#\G:5X!#[QZ!v+3!#BX-4!#BP%L!$6_'S6MQ1[Q3rQ6L!{f-3f4O2S6Nf5!#Ba'6!#Ba$4!#Ba0!|5-4O2O2S6O!sZ+^f5f6O2S6P!#ByR!#qf$!$wt6lO2O1S6Qp+01m!}$17p+0!#:c$bO8!z+-!#]Z=i2F2Zi!s4$FQ6C!#9H$o!#;T+!%4;&f!#;T$eO3S6!%~{'!#7u$1O4e!sg$!#C`$yQ3|!#C`eA!#C`,A!#C`-2KO1S6SO2S6T!#C`BAQ6S!#C`&!sX$U!#C`~!#C`7!tE$V!#@iCT!#C`XA!#C`+S!#C`%W!#C`9!v&$6U!#C`~!#C`4V!#C`IW!#C``A!#rL8!%KQ+!#@f24S!v>$J!$/d$Ze!%}W$1[E!#@b-Q29O4i2G1ipB012Gp!#^{/AQ!$meH!#@,+m!t_,!#@,Q!#rjd!s%%!#Xc2DQ4q!#Xc3!#nS=!#9='!#8n,!s20!#9U7!s+$6K!s[3!#9r/5Q3mO4!$Xk^!$^c87O6!#`WJ!s/%!$Nl$6O2!$Oy&|O2O3S6XO3S6YQ!$YLm!$qH%!t4%LO2S6Z!t#&S6[!#Z;h6ZO3Q4|Q6!$v]&S6\!#D`/!#p~a>!yz61Bf5!#;C%0Q6N!$hP'!#Ic$!&ek$X!y$$NQ6P!$65$6O!$6-6!$-MH>f0Q2kQ27Q!%uv'!#x1%1Q!%_13!s>%!%bZ$!}B+<f]faO9!}F-!#xP~!#xP-!}L8!$Y~%@O2S6]Q5C!}W'!sM26]!#cX8!}uD!$Yh$7O2f8!}G-4!}|H!sh/8!sh2!s2/!#Dy,8Q5I!~8I!#DqY!}L%!#z:M!|lE!|4/X!|4dCi2H4__x!#Tl$Hi2I4__x8!s4$!y+=5YQ!#Ep$!|W$5aO2!#Ew,29!$TH$!%k$%f3!&iK$^f8f9O!$r3%6P!&i`&5_!$8F$!#F3&5!#F3-6O2O2!&j2,7!xG$5!#F,;!$8yO!s+$H!s+$If0!}[21mO1O1!#ba1!%is3m!}h66fYf]p!#c&+=!}r-!#Fk=Q1pQ!#F<43!#F<-zQ3{Q2{Q1sQ2~O!&:j+!s4$S6^Q1!&5<A!%<k$!%<0+8!%<w$O3S6_!sc$vQ2~Q3lQ2}O3S6`!&0%1!#\s9f1O4!&0>5S6aO2S6bO2S6cO2g01\_g01^!s[$gQ2~fxg01_!#Z`+g!#@M'dg01`O!t2&!tS$BQ1[!t;$g01aXS6dQ18!#M7$e!#E9%eQ63!yD$nf1!#TMG!#5<=5D!$KW,!$K1,!#qn44p!#qn7f!#5?1!#qD$!#4T-m!#qi0g!s5/O!$wkw!$q,$!#m{I3cQ4;!#=B%59Q67O3S6h!#?Bh6hQ!$wr7!#?4WaQ!$r\7!v?;g!umM3fQ3eO!$1~&O7S6i!#pxe!{0$f!$TB$2Uf1Q5;!#TG$jQ1[Q6Nf1O2S6kQ1[Q56!#U=$l!$T|%6:f4!s\%4Q6!s\&m!#p_N!#TY/m!#[J%1nQ!|\%8!&v4%!#TX$!~@$c!#po/!#LhB2i2J2Hx!uk$J!s+$0!#O+G!#^f5lfTp+01a!$|'O6n!t=B!#^iU1n!vE'ofW!v1%!$vc`6oO8O5Q2{Q6^Q6cg01b!#7l&4iQ4KQ!%Bb&p!%hz$!tY-d!#YS$pO4Q3MQ4KO1S6qO3S6rp!#6P%p+01Xftg01c\Q!s=&p!#6X3dj!sB'O2Q6nQ6og0!#vU%eQ6pQ6q!s1+!%WfI!$-X>!|}@^!#~b1!|g?!v5$[f0f0O2!{J%!%[6%O1!wX-!#QdB!%Z0L!#jV>!#alD3o!uKH!#34$!~z'[Q3rQ3r!uV'!}z%f0!#?g&O2!u_MO7O9!#V?$gDS6s!ys6fQ3<O4Q6qO3f0O2g01hLQ2}!#^T-!%JJ3p,2HL!#<NB!#N62!#;T3!s+0!#Sj%4Q6g!#IT@!sO,5!#J10!#I3[!%4yW!$-m$1O2S6t!#<?Y6t!%_S+30O1!#Ts$u!#9`'g01ie!sr7O5!#<ibu!#<ir6t!sr3!w3:6i!#XU:6O6!$-CZ!s+$!#U?35YQ6jg01jIS6vO2Q6kQ6l!s<$mf7!#TxS>f0Q5!&0Q$[p,1Sf7!#<s$7!&2T%g01jfS6wO!#t7$!sQ'!$xi+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&08&!sH-d!sj2n!sH36!tx2!#L&+!sk,l!sI$6vO2!s$/Q!#lI%f7!#>i$6p!#lCQQ!#493!#K5%4!#4P2,1SQ6w!s>4!&5?/!sC5i!sC?!$Xn&2_!sC5!&3x-!s`5!&3Z&61!s`6!&2r-!#6N$!s$1f1O2eQ6sg01kj!%Y~>!sO$O:!#Aw-O8Q2{Q6_Q6bQ19Q1xQ6s!#OGIgO1O8Q6eO2O1g01m!wr$fp+01ip+01j!#O++f1frf1f0O2O6!#CD/6_e!tM$`Q6ag01nZ!sW$!wx%!%~G1flO6!#P=$g01oe!t:,!t50m!t5&5!uZ04!#Yy&zefj!s4'!s:'4!sr$[!s3$!&'tN33!#AG%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#YW$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%b[$hi2i3Ha!sy%ii2j3HS!%{}$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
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


Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis ADLERF : CkStmtF6a.adler32_run6aF.
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
Hypothesis HTABF : CkStmtF6a.ck_tabs_rngF RNG.
Local Abbreviation call_amcww := (DeflStWinF6a.call_amcww6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation DI_st_win_f := (DeflStWinF6a.DI_st_win_f ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation win_postA := (DStA6a_L.win_postA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation AF_wbytes_S := (DStA6a_L.AF_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation TOPA_wbytes_S := (DStA6a_L.TOPA_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation u3_postA := (DStA6a_M.u3_postA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation DI_eqst := (DeflKit6a.DI_eqst ROM mem S p zp ds sp K FR).
Local Abbreviation m1aA := (DStA6a_O.m1aA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m1bA := (DStA6a_O.m1bA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m1sA := (DStA6a_O.m1sA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m2A := (DStA6a_P.m2A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation mid_readA := (DStA6a_R.mid_readA ROM mem S p zp ds flush ra sp RNG HA HF AMEMCPY ADLERF CRCF HTABF).
Local Abbreviation m6_have := DStA6a_O.m6_have.
Local Abbreviation e3_stA := DStA6a_M.e3_stA.
Local Abbreviation MRDA := DStA6a_R.MRDA.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Local Ltac s_post :=
  repeat first [ apply AF_wbytes_S; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia]
               | eapply DStA6a_4.TOPA_trans; [ | apply TOPA_wbytes_S; [lia | rewrite ?length_Z_to_le_bytes; cbn; lia]] ].

(** * deflate_stored_mid and deflate_stored_slide through names (U's MID2 / MIDS / SL3) *)
Definition mhaveA (X : deflate_state) : Z := wrap32 (ds_window_size X - ds_strstart X).
Definition MSCA (s : deflate_state) : bool := Z.ltb (mhaveA s) (cs_avail_in (ds_strm s)) && Z.leb (ds_w_size s) (ds_block_start s).

Definition MID2A (s : deflate_state) : deflate_state * block_state :=
  let '(s, have) := if MSCA s then deflate_stored_slide s (mhaveA s) else (s, mhaveA s) in
  let have := if Z.ltb (cs_avail_in (ds_strm s)) have then cs_avail_in (ds_strm s) else have in
  deflate_stored_fin (MRDA s have) flush.

(* the state deflate_stored_fin starts from *)
Definition MIDSA (s : deflate_state) : deflate_state :=
  let '(s, have) := if MSCA s then deflate_stored_slide s (mhaveA s) else (s, mhaveA s) in
  MRDA s (m6_have s have).

Lemma mid_splitA : forall s, deflate_stored_mid s flush = MID2A s.
Proof. intros s. kref. Qed.

Lemma mid2_finA : forall s, MID2A s = deflate_stored_fin (MIDSA s) flush.
Proof.
  intros s. unfold MID2A, MIDSA. destruct (MSCA s); [destruct (deflate_stored_slide s (mhaveA s)) |]; reflexivity.
Qed.

Definition SL3A (s : deflate_state) : deflate_state :=
  let s := set_block_start s (ds_block_start s - ds_w_size s) in
  let s := set_strstart s (ds_strstart s - ds_w_size s) in
  set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)).
Definition SLMA (s : deflate_state) : deflate_state := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s.

Lemma slide_splitA : forall s h, deflate_stored_slide s h = (e3_stA (SL3A s), wrap32 (h + ds_w_size (SLMA (SL3A s)))).
Proof. intros s h. kref. Qed.

Lemma slm_wsA : forall s, ds_w_size (SLMA s) = ds_w_size s.
Proof. intros s. unfold SLMA. destruct (_ <? _); reflexivity. Qed.

Lemma m6_leA : forall Y h, 0 <= h -> 0 <= cs_avail_in (ds_strm Y) ->
  0 <= m6_have Y h /\ m6_have Y h <= h /\ m6_have Y h <= cs_avail_in (ds_strm Y).
Proof. intros Y h H0 H1. unfold DStA6a_O.m6_have. destruct (Z.ltb_spec (cs_avail_in (ds_strm Y)) h); lia. Qed.

Definition MPREA (X : deflate_state) : Prop :=
  ds_window_size X = 2 * ws /\ 0 <= ds_block_start X <= ds_strstart X /\ ds_strstart X <= 2 * ws
  /\ 0 <= cs_avail_in (ds_strm X) < 2 ^ 32
  /\ 0 <= ds_insert X <= 2 * ws /\ 0 <= ds_matches X < 2 ^ 31
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256)
  /\ 0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= arr_len (cs_input (ds_strm X))
  /\ 0 <= ds_wrap X <= 2 /\ (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) /\ 0 <= cs_adler (ds_strm X) < 2 ^ 64
  (* r2 (                  ,                    ): U's bound 2^64, which the run invariant gives (was 2^63) *)
  /\ 0 <= cs_total_in (ds_strm X) < 2 ^ 64
  /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256).

Local Abbreviation HREGM := (DStA6a_O.HREGM S sp).

(** * +0xc80 -> +0xf98 (zlib 1.4, mmap-port             from the exit tests with the loop's registers and a1 =
    strstart; to the fin with s8 = S, s11 = strm, s7 = sh(S), and high_water's address in s2 / s5 kept) *)
Theorem mid_runA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGSA regs -> getr regs 11 = zw (ds_strstart X) -> MPREA X ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xc80)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0xf98)) : word) M s6a_rom)
    /\ DI m1 M (MIDSA X) /\ AF M /\ SPLA M /\ FRMSA M regs0
    /\ getr R 24 = zw S /\ getr R 27 = zw strm /\ getr R 25 = zw 2147450880 /\ getr R 2 = zw SP
    /\ getr R 23 = zw (S / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (S + 5928)
    /\ getr R 18 = getr regs 18 /\ getr R 21 = getr regs 21 /\ K34A regs R.
Proof.
  intros regs regs0 m1 m X HDI HAF HSPL HFRM HRG P11
    (Hwsz & Hbs & Hss & Hai & Hins & Hmt & Hwb & Hni0 & Hni1 & Hw & Hcan & Had & Hti & Hib).
  pose proof HDI as (_ & (_ & _ & _ & Zs & _ & _ & _ & HC) & (Ews & _ & _)). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  assert (Emh : mhaveA X = ds_window_size X - ds_strstart X)
    by (unfold mhaveA; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  (* the read's facts from MPREA, for a state with the same strm and wrap *)
  assert (RBK : forall Y n, ds_strm Y = ds_strm X -> ds_wrap Y = ds_wrap X -> 0 <= n <= cs_avail_in (ds_strm Y) ->
                  DStA6a_R.RBOKA Y n).
  { intros Y n E1 E2 Hn. rewrite E1 in Hn. unfold DStA6a_R.RBOKA. rewrite E1, E2.
    refine (conj Hni0 (conj _ (conj Hw (conj Hcan (conj Had (conj Hti Hib)))))). lia. }
  destruct (MSCA X) eqn:Hsc.
  - (* the slide: +0xc80 -> __asan_memcpy(window, window + w_size, strstart - w_size) -> +0xd44 -> +0xdc0 -> the read *)
    pose proof Hsc as Hsc'. unfold MSCA in Hsc'. rewrite Emh, Ews in Hsc'. apply andb_prop in Hsc'. destruct Hsc' as [Hs1 Hs2].
    apply Z.ltb_lt in Hs1. apply Z.leb_le in Hs2.
    destruct (m1sA regs m1 m X HDI HAF HSPL HRG P11 ltac:(lia) ltac:(lia) Hai Hs1 ltac:(lia))
      as (R0 & Hms0 & HRM0 & A10 & A11 & A12 & A1 & Hfr0).
    pose proof HRM0 as (Q27 & Q25 & Q23 & Q9 & Q26 & Q2 & P20).
    match type of Hms0 with mstepsF _ _ _ (mkst _ _ ?M _) => set (M0 := M) in * end.
    set (Xs := set_strstart (set_block_start X (ds_block_start X - ws)) (ds_strstart X - ws)).
    assert (HDI0 : DI m1 M0 Xs).
    { subst M0 Xs. unfold DStA6a_O.m1s_mem.
      apply (DeflKit6a.DI_st_strstart _ _ _ _ _ _ _ _ _ _ _ HH); [| reflexivity].
      apply (DeflKit6a.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | reflexivity]. }
    assert (T0 : DStA6a_4.TOPA sp m M0) by (subst M0; unfold DStA6a_O.m1s_mem; s_post; exact (DStA6a_4.TOPA_refl sp m)).
    assert (HAF0 : AF M0) by (subst M0; unfold DStA6a_O.m1s_mem; s_post; exact HAF).
    pose proof (SPLA_top _ _ HSPL T0) as HSPL0. pose proof (FRMSA_top _ _ regs0 HFRM T0) as HFRM0.
    destruct (call_amcww R0 m1 M0 Xs 0 ws (Z.to_nat (ds_strstart X - ws)) ((waddr! (AddrA.f_deflate_stored + 0xd44)) : word) SP
                HDI0 HAF0 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia) A1 Q2
                ltac:(rewrite A10, Z.add_0_r; reflexivity) A11 ltac:(rewrite A12, Z2Nat.id by lia; reflexivity))
      as (R1 & M1 & Hms1 & Hag1 & C10 & C2 & Hfr1 & HG1).
    set (w' := arr_blit (ds_window X) 0 (ds_window X) ws (ds_strstart X - ws)).
    assert (HDIw : DI m1 (wbytes M0 (zw (W + 0)) (fbytes (arr_get (ds_window Xs)) ws (Z.to_nat (ds_strstart X - ws))))
                      (set_window Xs w')).
    { apply DI_st_win_f; [exact HDI0 | lia | lia | | | ].
      - intros j Hj. apply Hwb. lia.
      - subst w'. rewrite arr_len_blit. reflexivity.
      - intros i Hi. subst w' Xs. cbn [ds_window set_strstart set_block_start].
        rewrite (DStA6a_L.blit_getA (ds_window X)) by lia. rewrite Z2Nat.id by lia. reflexivity. }
    destruct (win_postA m1 M0 M1 Xs (set_window Xs w') 0 (fbytes (arr_get (ds_window Xs)) ws (Z.to_nat (ds_strstart X - ws)))
                regs0 HDI0 HAF0 HSPL0 HFRM0 ltac:(lia) ltac:(rewrite fbytes_length, Z2Nat.id by lia; lia) HDIw Hag1 HG1)
      as (HDI1 & HAF1 & HSPL1 & HFRM1).
    set (Xsw := set_window Xs w') in *.
    assert (HRM1 : HREGM R1 (ds_window_size X - ds_strstart X)).
    { unfold DStA6a_O.HREGM. rewrite (Hfr1 27%bv eq_refl), (Hfr1 25%bv eq_refl), (Hfr1 23%bv eq_refl),
        (Hfr1 9%bv eq_refl), (Hfr1 26%bv eq_refl), (Hfr1 20%bv eq_refl). repeat split; assumption. }
    (* +0xd44: matches, insert (DStA6a_P.m2A), have += w_size *)
    destruct (m2A R1 m1 M1 Xsw (ds_window_size X - ds_strstart X) HDI1 HAF1 HSPL1 HRM1 ltac:(lia) ltac:(lia)
                Hmt ltac:(change (0 <= ds_insert X < 2 ^ 31); lia) ltac:(change (0 <= ds_strstart X - ws < 2 ^ 31); lia))
      as (R2 & Hms2 & HRM2 & Hfr2).
    destruct (u3_postA m1 M1 Xsw regs0 HDI1 HAF1 HSPL1 HFRM1) as (HDI3 & HAF3 & HSPL3 & HFRM3).
    assert (Ess : ds_strstart (e3_stA Xsw) = ds_strstart X - ws)
      by (rewrite (DStA6a_M.e3_keepA ds_strstart (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
    assert (Estrm : ds_strm (e3_stA Xsw) = ds_strm X)
      by (rewrite (DStA6a_M.e3_keepA ds_strm (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
    assert (Ewr : ds_wrap (e3_stA Xsw) = ds_wrap X)
      by (rewrite (DStA6a_M.e3_keepA ds_wrap (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
    pose proof (DStA6a_M.e3_insA ds Xsw ltac:(change (0 <= ds_insert X <= 2 * ws); lia)
                  ltac:(change (0 <= ds_strstart X - ws); lia)) as Hins'.
    pose proof (m6_leA (e3_stA Xsw) (ds_window_size X - ds_strstart X + ws) ltac:(lia) ltac:(rewrite Estrm; lia)) as (Hh2a & Hh2b & Hh2c).
    (* +0xdc0 -> +0xf98 *)
    destruct (mid_readA R2 regs0 m1 _ (e3_stA Xsw) (ds_window_size X - ds_strstart X + ws) HDI3 HAF3 HSPL3 HFRM3 HRM2
                ltac:(lia) ltac:(rewrite Estrm; lia) ltac:(rewrite Ess; lia) ltac:(rewrite Ess; lia) Hins'
                (fun _ => RBK _ _ Estrm Ewr (conj Hh2a Hh2c)))
      as (R3 & M3 & Hms3 & HDI4 & HAF4 & HSPL4 & HFRM4 & D24 & D27 & D25 & D2 & D23 & D26 & D18 & D21 & KR).
    assert (EM : MIDSA X = MRDA (e3_stA Xsw) (m6_have (e3_stA Xsw) (ds_window_size X - ds_strstart X + ws))).
    { assert (ESL : SL3A X = Xsw) by (unfold SL3A; subst Xsw Xs w'; rewrite <- Ews; kref).
      unfold MIDSA. rewrite Hsc, slide_splitA, slm_wsA, ESL.
      change (ds_w_size Xsw) with (ds_w_size X).
      rewrite Ews, Emh, wrap32_mod, (Z.mod_small (ds_window_size X - ds_strstart X + ws)) by lia. reflexivity. }
    exists R3, M3. split.
    { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|].
      eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
    split; [rewrite EM; exact HDI4|]. split; [exact HAF4|]. split; [exact HSPL4|]. split; [exact HFRM4|].
    split; [exact D24|]. split; [exact D27|]. split; [exact D25|]. split; [exact D2|]. split; [exact D23|].
    split; [exact D26|].
    split; [rewrite D18, (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl), (Hfr0 18%bv eq_refl); reflexivity|].
    split; [rewrite D21, (Hfr2 21%bv eq_refl), (Hfr1 21%bv eq_refl), (Hfr0 21%bv eq_refl); reflexivity | k34A_chain].
  - (* no slide: +0xc80 -> +0xdc0 (DStA6a_O.m1aA / m1bA) -> the read *)
    assert (HR1 : exists R1,
      mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xc80)) : word) m s6a_rom)
             (mkst R1 ((waddr! (AddrA.f_deflate_stored + 0xdc0)) : word) m s6a_rom)
      /\ HREGM R1 (ds_window_size X - ds_strstart X)
      /\ (forall r : reg, reg_in r [10; 12; 13; 20]%bv = false -> getr R1 r = getr regs r)).
    { destruct (Z.leb_spec (cs_avail_in (ds_strm X)) (ds_window_size X - ds_strstart X)) as [Ha|Ha].
      - exact (m1aA regs m1 m X HDI HAF HSPL HRG P11 ltac:(lia) ltac:(lia) Hai Ha).
      - assert (Hbs' : ds_block_start X < ws).
        { unfold MSCA in Hsc. rewrite Emh in Hsc. apply andb_false_iff in Hsc.
          destruct Hsc as [H|H]; [apply Z.ltb_ge in H; lia | apply Z.leb_gt in H; lia]. }
        exact (m1bA regs m1 m X HDI HAF HSPL HRG P11 ltac:(lia) ltac:(lia) Hai Ha ltac:(lia)). }
    destruct HR1 as (R1 & Hms1 & HRM1 & Hfr1).
    pose proof (m6_leA X (ds_window_size X - ds_strstart X) ltac:(lia) ltac:(lia)) as (Hh2a & Hh2b & Hh2c).
    destruct (mid_readA R1 regs0 m1 m X (ds_window_size X - ds_strstart X) HDI HAF HSPL HFRM HRM1
                ltac:(lia) Hai ltac:(lia) ltac:(lia) ltac:(lia)
                (fun _ => RBK _ _ eq_refl eq_refl (conj Hh2a Hh2c)))
      as (R3 & M3 & Hms3 & HDI4 & HAF4 & HSPL4 & HFRM4 & D24 & D27 & D25 & D2 & D23 & D26 & D18 & D21 & KR).
    assert (EM : MIDSA X = MRDA X (m6_have X (ds_window_size X - ds_strstart X))).
    { unfold MIDSA. rewrite Hsc, Emh. reflexivity. }
    exists R3, M3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
    split; [rewrite EM; exact HDI4|]. split; [exact HAF4|]. split; [exact HSPL4|]. split; [exact HFRM4|].
    split; [exact D24|]. split; [exact D27|]. split; [exact D25|]. split; [exact D2|]. split; [exact D23|].
    split; [exact D26|].
    split; [rewrite D18, (Hfr1 18%bv eq_refl); reflexivity|].
    split; [rewrite D21, (Hfr1 21%bv eq_refl); reflexivity | k34A_chain].
Qed.

End Walk.
End FXG.
