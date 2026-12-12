(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the mid part's read: from +0xdac (s4 = have) to the fin +0xf8c against U's MRD: have = min(have, avail_in); have == 0 (DStA6a_O.m6zA); else avail_in -= have and __asan_memcpy(window + strstart, next_in, have) (m6nA, DeflStWinF6a.call_amciw6aF), the checksum by wrap (DStA6a_P.m3A, DStA6a_Q.call_adlW / call_crcW, m4A / m5A) and the tail (m7A: next_in, total_in, strstart, insert). U: DeflStored6u_A.mid_read_run. Kit: DStA6a_1's (               ). *)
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
Ltac2 kr_t_DStA6a_R () := KReplay.lz_vm "#$+lI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DStA6a_1?DSTORED_FRAME6a!t'p<!t',6a!vF25Logic3and00C9!tCT2E17BitsLib2BR!u+g6Segs6a8s6a_segs!{F>Z!zyI1!xirFdC56Stdlib6ZArith6BinInt1Z3mulC!{mr>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9x;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8_hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Bwh!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LiB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#IC:1!#W$;:comparison!t2>7!sL%eK!#Wo@1I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#[A<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#c<-!sF81!t@A=!t@0C!zI<4find!vgE3!#Nrqapart_ij!tg6;ZifyClasses;rew_iff_rev!#?b2Peano2lt!siB5mkrelI!#M/?0!#6==6inj_lt!y_I5!#R}YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#c%X3D6S@!#FI,_free:zr_!#>#$sK!tAA1!#E1_Acells_write_other!#3sE5!sJF3!#8uA!#3F6!#8u:2!xnD5Psatz06!sOK!tLO!#6-E5!sIE7!{&I!#8:F6!#`>8or!#9@7!uv85!sOK7!#BtaA!#T4,!#Ac%!swa8zsl_SIZE!#L|78eq_ind_r!sD86!sD%!#`V<to_na!#KLs9!#KL$p!#Fa[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#SJZ7RomRead<wr_ok_!#c6^!sq':!sq%reflC!#y^?;bv_unsigned!#I\qrom!sL%!#VZa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[%s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!vHe!#|;&R3FXG4Walk=!z#%!#jf$A!xD`=!#\o$!zy'!#o-UStoreOk<!tb&grows".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored3 ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a DeflStWinF6a DStA6a_4 DStA6a_6 DStA6a_A DStA6a_L DStA6a_O DStA6a_P DStA6a_Q.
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
  ltac2:(KReplay.run1z (kr_t_DStA6a_R ()) [] "#'`4p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007iS1Af4f3f2O<g009CS1Bg009^S1Cg00:_S1Dg00<3S1E!uR5<QS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=6S1M!vP:Q1@O6S1N!vu1g00>GS1Og00>dS1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@CS1S!wiFQ1@Q1Af5f4g00ATS1Tf3!xR$BnS1U!s2&DFS1V!s2&E^S1Wf3O1O?!t8%G6S1XQ!y;$GPS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HjS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JGS1[g00JcS1\!u,&AO2S1]f3O2Q!sB$K@S1^!u<$K]S1_g00L=S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00L]S1af8g00M_S1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00Nc!uEC5flushp,2ra!uR-p,2HHO<g00P:!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QSS1cQ1Df@g00RVS1dp,1pO!#5}$!#4k$S^S1eg00T=S1f!s8$T\S1g!vA$Tf?O1!ua$UnS1h!s:/O7!w&$!t'+W@S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9XFS1l!t#'jQ!se,V!se1V!se-g00YLS1m!sj'ZWS1n!sj%!vm&1SQ1W!sX$6!sV%[]S1o!sV$!sH$!sD'4!sD%\fS1p!sA23!sA%^BS1q!x#MAf@!sg'<g00_WS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`iS1sf[O1Q1B!sn%!s3&g00b@S1tg00cGS1u!tyBWfZO1O8f\f[O!#Lw%dYS1vf[Q!#\}'@O2S1wQ1@O3Q19g00e]S1xQ1XQ1;!u4%f0O1g00f6S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fXS1}g00gfS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i?S21!s`+O2O1S22g00jZS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l7S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lU!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00n0S2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nMS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00niS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1106S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/1<S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012AS2{!$AW3!$G;<!$H:42!#9C,5O1S2|!#944S2}O6!uH1Q1R!tu&g!tu&e!tu%dO3S2~p+01f!$BpN2}!tk92RO1S30O1S3!t_/32!tL&h!tL533Q2~Q1T!tR%1Q1U!s0+V!s0+W!s0&O?S3!#r0$!#B^$Y!sH+!$>V8!sE+!$>Y5!sB+!$>\0S35O2g012\!#?qS2}Q32p,2HH!w0$!t/$!ud$!ub$p+01`g0146S36!#A=2f!vH$2S37O1S38!#;#&_Q37!s>%9Q!s[&:!v^%2S3:O1S3;!sQ-!s7$<O2S3=Q36Q25O1S3>!sG&26O2S3?g014[S3@Q1jQ2NO2S3AQ!#?=%jO2S3!#E9'NO2!s?&2OO2!#^H$S3C!s/'D!tF'!s\$Eg015CS3Fg015_S3G!t,%f1O3pB0000i212HapB0121S3HQ3EQ3F!t9'!t-+pB1!sF$If1g016CS3Jg016]g017C!t<'O2Q3BeS3KO1S3LQ3C!x=$=g017dS3Mg018DS3NO1Q1>Q3NO1g0190S3O!sK%9NS3PQ1=f!xZ$Q!t8$9lS3RQ1=O1O4S3Sg01:JS3T!s8$g01:hS3Ug01;LS3V!s;'<7S3Wg01<VS3XQ3Xg01=6S3Yg01=VS3ZQ!sQ&Q3WQ!sG$Q!sB$>:S3[!tX%>eS3\!s1%?HS3]!u>$3O2S3^g01?kS3_Q1=Q3!tw$`O3S3ag01@NS3bQ!sT&!#D{%2S3cO4g01A5S3dO7Q1yQ3XO1Q!tU9Q!tP$Q!tK$Q3^Q!t6%2}O2S3eO3S3fQ3bQ3cO4Q3dO7S3gO8g01AU!ss,YO2S3hg01B7f0f2Q!wo$BiS3ig01CIS3jO2Q1XQ!s6%if0f!w~$jO3dg01DU!t?$9f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__x2!s4$6!x|%Q1[Q1\f0!v\$f!#E0&\f1!u]$f2!z005!s+$6f0p+01l!~&$p!#7i$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!tg%!#3G&O2S3l!~@&eQ38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!{c-!x7$MQ!{\/Q!{W$Q3Qf1Q!{W%!yq$mO4Q!{@&Q3U!y49!yK>g01E4S3n!yP'cO3S3oQ!zP,F!zP+p!yU+q!zN,qO8Q3hQ3k!xX%!xL%!xC%!x;%!x3%i2=4__x3!s4$=!uZ,!$Nn$0f!t/$r!yj$!s9%1f2O2!uX%s!xH5!s+$=f0!#<E%_!#6G+kO2O1S3t!xh%+01`O!x8%7!x8%!xD/!x;%!x2%!x&%OCQ2{Q34Q35Q2{!$84$Q2~!$H1D!#8A&!$H4+!s8+!$?Z,!sq$!$@=8!sg4!s8,O7S3u!sj1!$9l8!sj4V!sj0v!sj$m!sj'!$4c5!sU'6S3w!sS$o!sS%!sJ$!sF-4S3x!sF$p!sC63S3y!sC$q!#?_I32Q!#>r%!sj+<S3z!#q-,!s=&!#?1A5S3{O2S3|O2S3!}/$~O2S40O2S41O2g01EWS42!#>D]Q1fQ1kg01FnS43g01GYS44!s<%O2Q3Bg01H1S45g01HVS46Q1=Q44Q1_Q2Ug01I5S47Q1fQ29Q3JQ1=Q29O2S48!x4$j!s:&1jO2S49O<!#35G!#3+3!#;>$!~r,!#9$?_!tS,:g01IWS4;!s<&!tU%<!~S&!~C;Q3Bf0!|oN4Q43!v1$k!$V`&!s%2kO1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4C!#@X$!#[?+4O1S4DO1S4EO2S4FQ45Q!wC1Q47!w&&49Q4CQ4E!w3&!sX%G!w3~!w3+4<Q!v{+!tE%H!v{C4F!v{QO@g01J>S4Ig01KES4Jg01Ka!x=$=O2S4KQ1fg01LAQ2}!{c%2sp!{h1O6S4Lg01MTS4M!s`%Q29Q29O4S4NO4S4OQ4JQ4KQ1kQ4LQ4NO4!|l$N4S4PQ1Dp!#J6$!#61Fg!#613!s8$p!#H7/UQ!#H,4g!#H,%4QO1S4R!#GZ+!s7%SO2S4T!#H0/fO2S4UO1S4V!sT-U!sl%W!|m~!uw'O2S4XQ3bQ4X!xeC1[!vT,!sc'!xwCS4Y!xz/S4ZQ4RQ4TQ4VQ!uV=p-0Q!#?Q6PQ1=f!u%$[!#?DAg01OCS4\!#?`SQ4:!{v$^!v+&g01OgS4]!sX7f3O6S4^!#G/J4:Q3b!t$,S4_!#@4Bi2>4__p!#EW$>!v4&1B!#MG$f0!#EI+29!v5%`!#?{3>f0Q2X!{^+fMO3!wxA!wu/!wrC@!#5D&7O1S4aO2S4bQ!#OB'4a!#OB+JQ1j!s7$S4c!#OM'4d!s/'e!#Nh%!#O8$4a!#O8+!#O2%4f!#O2/!sk,!#O2%4gQ3LQ4df4Q3KO1S4h!y],1!#Nv%PKS4iQ3Ng01PkS4jg01QWS4k!sD%R@S4l!sR$kO2S4mQ!s?$Q!s:&!$hB%2S4n!s9'!}q$oO3S4pO3S4qg01RiS4rO2!zw'O3S4s!#GO2!s+%mf2!}k'O4f!}w+O4S4t!#G_B!{<:!zb:5O6S4u!~pB!#H7%g01SUS4v!uo$<!#H:&4O2S4wO3S4xO3Q3bg01T8S4y!sL&11Q2M!uc%z!{A&O7S4{!{{,!#IvTQ3cg01T[S4|Q4x!#4G&!#P}H!#JS&!u=&XQ3cO3O3S4}Q3bQ!u,,8O3S4~!}C'50O8!#JSH!#JK$!}I1!s%%Bf3!#JY&!#nc$f!#yj$!#mm%51!#[[$f!$6=%f3O2S52O!s['!s=%!#6X$f!$sI$!{N0!#K47!~C,V!#]4+!#:l-21!#:l$!~_'PfqO6!~a%i2?!#Pd$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/OL!}D0!{{;!#PX&!|%/!|5:!|2Z!yPAe!#Po,5O2S53!z8'!|j:4O6S54!zX/!{QW\Q1=Q53Q3`!|m$!#8p+!s}+4_!z[P>S55!zX-!#76$}f1!#W8$!#WI%2!#[8$56!#9:,2!z+B>S57f0Q2P!#Wc'mfUp+01bO!#WO$!#9LGS58!yFB4bQ4eQ4fQ!#7}&Q!#7v3!y[6Qf!#6c33!yT-!s2-!yV\!#6GC!yS$4DO2S59Q3bQ!#5i,!y;aoQ3bQ59!#5aP!s[$!#5:'!#57VS5:!#5:6f!#5'&Q3s!#4l&!#4}$;!#4bKS5!$'N&}!ye$O2S5=!#Y14oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5>!z;B1=!s%34iQ3NQ4j!#>Q/4?O2S5?!s:1>O2S5@!s:'mQ4nO3S5AO3S5BO3S5CQ4rO2!sw3!sl3=O2S5DQ4oO3S5EO3Q!#?;15FO3!#6@8PQ1=f4O2S5Gf2!s5&5O2S5H!#6=$!sL%!{m%f3!s\06O2S5If6!|4/S5JO4S5K!#H;DUBS5L!{=V!#=C$!#gH$!|J$2SO2S5MQ3eO3S5N!s-$!#G]05O!#>?P!#@V'GO2S5PO3S5QO3S5R!|`$N!#@A+5S!#@AaQ4|Q5Q!}Y4U!v6\pQ4wO3S5T!ty$M!ux+U!#9gfM!#9g+!#dr'5V!t$+!x=W!#BA$!su+!sSA!uL%!xF-W!#4Q$S5X!#4XPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%!#i<,!s%'g01UfS5Y!#4s$Q1\f5!#j=$5Z!#l1$0!#fz'!#CZ&4O2O2Q5Z!#CZ$[!#CZ1!||$\!#CZ'4!s7%]f7O2S5!$49$\f8!#<j%_!sD%`Q!tO'f4!#D2-5O2O2f6!tP+6!sl%a!~@%b!#6e3!#6qBA!s+$B!s+$C!#hu'!#Dc'!#hm%!#XY/m!#Dk06fmp+01`p+01aO:!#7/,!#[E<@i2D1A!s3$DQ2{Q3uQ41Q!#cxc4=!#`B&fQ4=!#Px'!#_b%!$:Z$5cO2S5d!#__9fQ29Q48Q4=Q5c!#__%!sX%e!#__~!#__':!#__+!tE%f!|F+!#Yx95d!#c\W4=Q!#b|&5c!#`s$5g!v39!v&%5e!#bl%!#ba~!#ba+5fQ4;Q!#bVD5g!#bVRQ4IQ!#aO'4=!#aO+Q!#aJ-!#ob<g!#ob3!#a@5Q!#LlF!#e{c3bQ!#imD1[!u;$j!#`#D!vH/S5h!#_|]!#_rC!#Gs;_Q!#^{/!#^ND!#Ej&i!#^I+!#L#$!#^I&!#^?6S5jf0Q2\!xV+fI!#^Bm!#KqG!#Dn1!#\J%g01V@S5!s1'i!sT$jO2S5lQ4nO3Q4oO3!#D+5m!wA,!#[rD{!#@be4w!#K=P!#B_4!#Yx$5n!#KV/S5o!#Yjc!#YJ+f3!#Y?,5!#Y3NS5pf0Q2Z!#Y64U!#Y6,!yS'Lfm!#KH`Q58Q!#KKd!#JR'!yV$Q5lQ5@O3Q5A!yI,5FO3S5q!yD+!#I>CQ!#G$hP!xN+r!suC!#FHD!#Eha!z1%!#Eh+!#E;+s!z:VA!#E'$!#D{:Q!#D<+f5O3Q5^Q!#Cb05\!#CV%!#CCbS5t!#CFCU!#CF,!z{'6fi!#CFT!s-$!#CA$vQ40!#CAe>!#CA,>!#CA+QO2S5u!#C4B>Q1Q!$#z&!sX$v!#C4~!#C46!tE%w!#@=Cu!#C4X>!#C4'1Q!#C4%x!#C49!v&$5v!#C4~!#C44w!#C4Ix!#C4`>!#C49!$3+<g!$3+3!#C45MQ!#@|HQ5iQ!#>x$a!tB+fE!#>x~!#>x5!#>&,!#[-/!#Z`%2Q3m!#j6g!#c^B!#X{$!#cSM!#8I,!#=|XQ!#='$^!$M&+!xY/!#='&!w^'Hfi!#='~!#=';!#<L,!#o045Hf4!#o0;5J!wsE!#;79!#^?T53O3!#[1$!#^-,!#>%f3!#DG2!#<Ee!#:y,Z!#:y9V!#:y,!xq'6fe!#:y_wQ3~!#:ye@!#:y,@!#W</GO1S5yO2S5z!#;%B@Q5y!#W7&!sX${!#W7~!#W77!tE$|!#82Cz!#;%X@!#W7+y!#;%%}!#;%9!v&$5{!#;%~!#;%4|!#;%I}!#;%`@!$9`/WR!#;'+!$FE9g!$]#$!#:l+I!$Fy$!s\DO6e!#;;P!st,f=!#;;O2fe!#;?_!#V]l^!#5}I!$D]%gO2O3S5~!#;0;!yH@~!#vi1!#WoF!#Wl'f1!#h2'2gO2S60!#v]&!$PE%!s=$!$4d2!$7G,f!wt,@!wt0!#;OT1!$tN/g01XcS61O2S6!tO%eQ5!$a-%!zH$!s7$>!s\%!s7$Q3<O2S63!sS&!#<@L!#R?'5B!#u|8@Q!#uc5O3S64!#A[B!#<}$G!#<}-S65O4S66f1Q!$VkF!#u3h30O2S67!#u3$68!#u34!y{G68!#=Yi!tm%cQ3pO3S69!t&$7!#=g2!#sg\67!#sg+c!#>f3!#TzV~!sr1!sS@!uF%!vw+!#UL$!#@$TQ!#Ct/!#s,,3!#s,$6:!s-&;!#s0&60Q6:!}r'5;f4!$0@'5!$`t$3O2!#Uj+3!~8$!sK'5]!$7^$!#UkL!#Aa&!#AW'!~e'6!#AC,7!~o-!#7_<!tb%6!#ME$!uB&3!%$K,O2eO>!sR$!#Ag$xQ3}!#AgeB!#Ag,B!#Ag/5O1S6<O2S6=!#AgBBQ6<!#Ag%!sX%>!#Ag~!#Ag6!tE%?!#>pB6=!#AgXB!#Ag'6<!#Ag$6@!#Ag9!v&$6>!#Ag~!#Ag36?!#AgH6@!#Ag`B!#Ag/YkQ1}Q20Q1}!$a|%!$we$i!$we%!#Ad&O3!%-O-!$Tg6f0O2S6A!#V:$!s3%BO7i2E1!$rk$Eg01ZI!%>j'!#B3&1S6C!tK+!tH%!t7=6AQ6BO7!sv%p+01EQ20f[O6!se,h!se>2q!#X$%2!tm$DO7!#Xd+i!s^A6!sK$!$x7$f0!$Vv5h!$Vv%6EO1S6!$M;&1_Q6E!s>%G!$Vs/gO2S6HO1S6I!sQ-H!sQ%JQ!$Ta0Q6FQ6GQ6IQ6J!#EMDr!u@,f9!#ENO!t5A!#YcC!{e4S!#EMY54!#;cAo!|9$!#E7550!$C&N!$C#-f!~x$3r!#Dd2!$+z,2!$J-4!#9G0>f0Q2pQ2q!wH-<!$m|/!#DzT!xiH5Q!$DC2nfVp+01c!$DCN!xnYQ5:Q5<f0Q!$>x520!$>x&1fYp+01e!#\Qa!tpA!#\H1!#FS9!$=-$!#\6,!$=%85Hf5!#Fj-K!$F2F!#\]Zo!#\G:5X!#[QZ!v+3!#BX-4!#BP%L!$6_'S6MQ1[Q3rQ6L!{f-3f4O2S6Nf5!#Ba'6!#Ba$4!#Ba0!|5-4O2O2S6O!sZ+^f5f6O2S6P!#ByR!#qf$!$wt6lO2O1S6Qp+01m!}$17p+0!#:c$bO8!z+-!#]Z=i2F2Zi!s4$FQ6C!#9H$o!#;T+!%4;&f!#;T$eO3S6!%~{'!#7u$1O4e!sg$!#C`$yQ3|!#C`eA!#C`,A!#C`-2KO1S6SO2S6T!#C`BAQ6S!#C`&!sX$U!#C`~!#C`7!tE$V!#@iCT!#C`XA!#C`+S!#C`%W!#C`9!v&$6U!#C`~!#C`4V!#C`IW!#C``A!#rL8!%KQ+!#@f24S!v>$J!$/d$Ze!%}W$1[E!#@b-Q29O4i2G1ipB012Gp!#^{/AQ!$meH!#@,+m!t_,!#@,Q!#rjd!s%%!#Xc2DQ4q!#Xc3!#nS=!#9='!#8n,!s20!#9U7!s+$6K!s[3!#9r/5Q3mO4!$Xk^!$^c87O6!#`WJ!s/%!$Nl$6O2!$Oy&|O2O3S6XO3S6YQ!$YLm!$qH%!t4%LO2S6Z!t#&S6[!#Z;h6ZO3Q4|Q6!$v]&S6\!#D`/!#p~a>!yz61Bf5!#;C%0Q6N!$hP'!#Ic$!&ek$X!y$$NQ6P!$65$6O!$6-6!$-MH>f0Q2kQ27Q!%uv'!#x1%1Q!%_13!s>%!%bZ$!}B+<f]faO9!}F-!#xP~!#xP-!}L8!$Y~%@O2S6]Q5C!}W'!sM26]!#cX8!}uD!$Yh$7O2f8!}G-4!}|H!sh/8!sh2!s2/!#Dy,8Q5I!~8I!#DqY!}L%!#z:M!|lE!|4/X!|4dCi2H4__x!#Tl$Hi2I4__x8!s4$!y+=5YQ!#Ep$!|W$5aO2!#Ew,29!$TH$!%k$%f3!&iK$^f8f9O!$r3%6P!&i`&5_!$8F$!#F3&5!#F3-6O2O2!&j2,7!xG$5!#F,;!$8yO!s+$H!s+$If0!}[21mO1O1!#ba1!%is3m!}h66fYf]p!#c&+=!}r-!#Fk=Q1pQ!#F<43!#F<-zQ3{Q2{Q1sQ2~O!&:j+!s4$S6^Q1!&5<A!%<k$!%<0+8!%<w$O3S6_!sc$vQ2~Q3lQ2}O3S6`!&0%1!#\s9f1O4!&0>5S6aO2S6bO2S6cO2g01\_g01^!s[$gQ2~fxg01_!#Z`+g!#@M'dg01`O!t2&!tS$BQ1[!t;$g01aXS6dQ18!#M7$e!#E9%eQ63!yD$nf1!#TMG!#5<=5D!$KW,!$K1,!#qn44p!#qn7f!#5?1!#qD$!#4T-m!#qi0g!s5/O!$wkw!$q,$!#m{I3cQ4;!#=B%59Q67O3S6h!#?Bh6hQ!$wr7!#?4WaQ!$r\7!v?;g!umM3fQ3eO!$1~&O7S6i!#pxe!{0$f!$TB$2Uf1Q5;!#TG$jQ1[Q6Nf1O2S6kQ1[Q56!#U=$l!$T|%6:f4!s\%4Q6!s\&m!#p_N!#TY/m!#[J%1nQ!|\%8!&v4%!#TX$!~@$c!#po/!#LhB2i2J2Hx!uk$J!s+$0!#O+G!#^f5lfTp+01a!$|'O6n!t=B!#^iU1n!vE'ofW!v1%!$vc`6oO8O5Q2{Q6^Q6cg01b!#7l&4iQ4KQ!%Bb&p!%hz$!tY-d!#YS$pO4Q3MQ4KO1S6qO3S6rp!#6P%p+01Xftg01c\Q!s=&p!#6X3dj!sB'O2Q6nQ6og0!#vU%eQ6pQ6q!s1+!%WfI!$-X>!|}@^!#~b1!|g?!v5$[f0f0O2!{J%!%[6%O1!wX-!#QdB!%Z0L!#jV>!#alD3o!uKH!#34$!~z'[Q3rQ3r!uV'!}z%f0!#?g&O2!u_MO7O9!#V?$gDS6s!ys6fQ3<O4Q6qO3f0O2g01hLQ2}!#^T-!%JJ3p,2HL!#<NB!#N62!#;T3!s+0!#Sj%4Q6g!#IT@!sO,5!#J10!#I3[!%4yW!$-m$1O2S6t!#<?Y6t!%_S+30O1!#Ts$u!#9`'g01ie!sr7O5!#<ibu!#<ir6t!sr3!w3:6i!#XU:6O6!$-CZ!s+$!#U?35YQ6jg01jIS6vO2Q6kQ6l!s<$mf7!#TxS>f0Q5!&0Q$[p,1Sf7!#<s$7!&2T%g01jfS6wO!#t7$!sQ'!$xi+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&08&!sH-d!sj2n!sH36!tx2!#L&+!sk,l!sI$6vO2!s$/Q!#lI%f7!#>i$6p!#lCQQ!#493!#K5%4!#4P2,1SQ6w!s>4!&5?/!sC5i!sC?!$Xn&2_!sC5!&3x-!s`5!&3Z&61!s`6!&2r-!#6N$!s$1f1O2eQ6sg01kj!%Y~>!sO$O:!#Aw-O8Q2{Q6_Q6bQ19Q1xQ6s!#OGIgO1O8Q6eO2O1g01m!wr$fp+01ip+01j!#O++f1frf1f0O2O6!#CD/6_e!tM$`Q6ag01nZ!sW$!wx%!%~G1flO6!#P=$g01oe!t:,!t50m!t5&5!uZ04!#Yy&zefj!s4'!s:'4!sr$[!s3$!&'tN33!#AG%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#YW$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%b[$hi2i3Ha!sy%ii2j3HS!%{}$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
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
Local Abbreviation call_amciw := (DeflStWinF6a.call_amciw6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation DI_st_win_f := (DeflStWinF6a.DI_st_win_f ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation win_postA := (DStA6a_L.win_postA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation AF_wbytes_S := (DStA6a_L.AF_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation TOPA_wbytes_S := (DStA6a_L.TOPA_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation AF_strm_agree := (DStA6a_A.AF_strm_agree ROM mem S p zp ds flush ra sp HA).
Local Abbreviation top_strm := (DStA6a_A.top_strm ROM mem S p zp ds flush ra sp HA).
Local Abbreviation top_agreeA := (DStA6a_6.top_agreeA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation DI_eqst := (DeflKit6a.DI_eqst ROM mem S p zp ds sp K FR).
Local Abbreviation m6zA := (DStA6a_O.m6zA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m6nA := (DStA6a_O.m6nA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m3A := (DStA6a_P.m3A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m4A := (DStA6a_P.m4A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m5A := (DStA6a_P.m5A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m7A := (DStA6a_P.m7A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation call_adlW := (DStA6a_Q.call_adlW ROM mem S p zp ds flush ra sp RNG HA HF ADLERF).
Local Abbreviation call_crcW := (DStA6a_Q.call_crcW ROM mem S p zp ds flush ra sp RNG HA HF CRCF HTABF).
Local Abbreviation m6_have := DStA6a_O.m6_have.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Local Ltac strm_agree :=
  repeat (apply agree_out_wbytes;
          [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia ]);
  apply agree_out_refl.

(** * the model's read into the window (U's MRD, read_buf_win_eq) *)
Definition MRDA (s : deflate_state) (have : Z) : deflate_state :=
  if negb (Z.eqb have 0) then
    let '(s, _) := read_buf s (RB_window (ds_strstart s)) have in
    let s := set_strstart s (ds_strstart s + have) in
    set_insert s (ds_insert s + MIN have (wrap32 (ds_w_size s - ds_insert s)))
  else s.

Definition rb_nA (X : deflate_state) (size : Z) : Z :=
  if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X).

Lemma read_buf_win_eqA : forall X off size,
  0 <= ds_wrap X <= 2 ->
  read_buf X (RB_window off) size =
  (if rb_nA X size =? 0 then X
   else set_strm (set_window X (arr_upd (ds_window X) off (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (rb_nA X size))))
          (DStA6a_A.rbx_csA (ds_strm X) (ds_wrap X) (rb_nA X size)),
   rb_nA X size).
Proof.
  intros X off size Hw. unfold read_buf, rb_nA, DStA6a_A.rbx_csA, DStA6a_A.rb_ioA. cbv zeta.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); destruct (_ =? 0) eqn:E; [rewrite Z.eqb_eq in E; rewrite E; reflexivity | |
    rewrite Z.eqb_eq in E; rewrite E; reflexivity |];
    (destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1];
     [ dsred; rewrite W1; reflexivity
     | dsred; destruct (Z.eqb_spec (ds_wrap X) 1); [lia|]; destruct (Z.eqb_spec (ds_wrap X) 2); reflexivity ]).
Qed.

(* the read's facts on the state it reads from (U's RBOK) *)
Definition RBOKA (X : deflate_state) (n : Z) : Prop :=
  0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X))
  /\ 0 <= ds_wrap X <= 2 /\ (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) /\ 0 <= cs_adler (ds_strm X) < 2 ^ 64
  (* r2 (                  ,                    ): U's bound 2^64 (was 2^63); the read stores wrap64 (total_in + n) *)
  /\ 0 <= cs_total_in (ds_strm X) < 2 ^ 64
  /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256).

(** * a checksum call's frame below SP: DI, AF and the frame facts across it *)
Lemma ck_postA : forall (FRc : Z) m1 M M' Y regs0, 0 < FRc <= 160 ->
  DI m1 M Y -> AF M -> SPLA M -> FRMSA M regs0 -> agree_out [(SP - FRc, FRc)] M M' -> (forall x, M x <> None -> M' x <> None) ->
  DI m1 M' Y /\ AF M' /\ SPLA M' /\ FRMSA M' regs0.
Proof.
  intros FRc m1 M M' Y regs0 HFc HDI HAF HSPL HFRM Hag HG.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold DSTORED_FRAME6a, DSTORED_FR6a, HIGHMEM_LO in *.
  assert (WINc : forall x, in_franges [(SP - FRc, FRc)] x -> sp - DSTORED_FRAME6a <= x < sp - DSTORED_FR6a)
    by (intros x [Hx|[]]; unfold DSTORED_FRAME6a, DSTORED_FR6a; lia).
  assert (T : DStA6a_4.TOPA sp M M').
  { intros a w v Ha0 Ha1 Hc. apply (top_agreeA _ _ _ Hag); [intros x [Hx|[]]; cbn in Hx; lia | lia | lia | exact Hc]. }
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 M M' Y _ HDI Hag WINc); [| exact HG].
    pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
    unfold mapped, DSTORED_FRAME6a in MF3. intros x [Hin|[]]. apply MF3. lia. }
  split.
  { pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _). pose proof HC3 as (_ & _ & _ & _ & Eo & Ha & _).
    apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm Y) M M' HAF Hag); [| lia].
    intros x Hx. specialize (WINc x Hx). unfold DeflKit6a.GDo. cbn [in_franges]. left.
    unfold DSTORED_FRAME6a, DSTORED_FR6a in WINc. lia. }
  split; [exact (SPLA_top M M' HSPL T) | exact (FRMSA_top M M' regs0 HFRM T)].
Qed.

(** * the tail's four stores (DStA6a_P.m7_mem) at the DI level *)
Lemma m7_postA : forall m1 MB Y n regs0,
  DI m1 MB Y -> AF MB -> SPLA MB -> FRMSA MB regs0 ->
  0 < n -> 0 <= cs_next_in (ds_strm Y) -> INP + cs_next_in (ds_strm Y) + n < 2 ^ 63 -> 0 <= cs_total_in (ds_strm Y) < 2 ^ 64 ->
  0 <= ds_strstart Y -> ds_strstart Y + n <= 2 * ws ->
  let Y' := set_strm Y (DStA6a_A.rb_ioA (ds_strm Y) n) in
  DI m1 (DStA6a_P.m7_mem S p zp ds MB Y n)
     (set_insert (set_strstart Y' (ds_strstart Y + n)) (DStA6a_P.m7_ins ds Y n))
  /\ AF (DStA6a_P.m7_mem S p zp ds MB Y n) /\ SPLA (DStA6a_P.m7_mem S p zp ds MB Y n)
  /\ FRMSA (DStA6a_P.m7_mem S p zp ds MB Y n) regs0.
Proof.
  intros m1 MB Y n regs0 HDI HAF HSPL HFRM Hn Hni0 Hni1 Hti Hss0 Hss1 Y'.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HDI as (_ & (_ & _ & _ & Zs & _ & _ & _ & HC) & _). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  apartF 1%nat 6%nat A16. unfold zsl_SIZE in Hstrm.
  unfold DStA6a_P.m7_mem.
  replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
  replace (INP + cs_next_in (ds_strm Y) + n) with (INP + (cs_next_in (ds_strm Y) + n)) by lia.
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 MB Y (cset_next_in (ds_strm Y) (cs_next_in (ds_strm Y) + n)) 0 8%nat
                (INP + (cs_next_in (ds_strm Y) + n)) HDI
                (zsl_upd_next_in s6a_segs MB strm zp S (ds_strm Y) (cs_next_in (ds_strm Y) + n) Zs ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm Y) + n) (wrap64 (cs_total_in (ds_strm Y) + n)))
    by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ (DStA6a_A.rb_ioA (ds_strm Y) n) 16 8%nat
                (wrap64 (cs_total_in (ds_strm Y) + n)) HDI1
                (zsl_upd_total_in s6a_segs _ strm zp S _ (wrap64 (cs_total_in (ds_strm Y) + n)) Zs1 ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  rewrite DStA6a_A.ss_ssA in HDI2. fold Y' in HDI2.
  set (M2 := wbytes (wbytes MB (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm Y) + n))))
               (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm Y) + n)))) in *.
  assert (AG2 : agree_out [(strm, 112)] MB M2) by (subst M2; strm_agree).
  pose proof (AF_strm_agree MB M2 HAF AG2) as HAF2. pose proof (top_strm MB M2 AG2) as T2.
  split.
  { apply (DeflKit6a.DI_st_insert _ _ _ _ _ _ _ _ _ _ _ HH); [| reflexivity].
    apply (DeflKit6a.DI_st_strstart _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI2 | reflexivity]. }
  assert (T4 : DStA6a_4.TOPA sp M2 (wbytes (wbytes M2 (zw (S + 172)) (Z_to_le_bytes 4 (ds_strstart Y + n)))
                                      (zw (S + 5932)) (Z_to_le_bytes 4 (DStA6a_P.m7_ins ds Y n)))).
  { eapply DStA6a_4.TOPA_trans; [| apply TOPA_wbytes_S; [lia | rewrite length_Z_to_le_bytes; cbn; lia]].
    apply TOPA_wbytes_S; [lia | rewrite length_Z_to_le_bytes; cbn; lia]. }
  assert (T24 : DStA6a_4.TOPA sp MB (wbytes (wbytes M2 (zw (S + 172)) (Z_to_le_bytes 4 (ds_strstart Y + n)))
                                      (zw (S + 5932)) (Z_to_le_bytes 4 (DStA6a_P.m7_ins ds Y n))))
    by (eapply DStA6a_4.TOPA_trans; [exact T2 | exact T4]).
  split.
  { apply AF_wbytes_S; [ | lia | rewrite length_Z_to_le_bytes; cbn; lia].
    apply AF_wbytes_S; [exact HAF2 | lia | rewrite length_Z_to_le_bytes; cbn; lia]. }
  split; [exact (SPLA_top _ _ HSPL T24) | exact (FRMSA_top _ _ regs0 HFRM T24)].
Qed.

Local Abbreviation HREGM := (DStA6a_O.HREGM S sp).

(** * +0xdc0 -> +0xf98: the read into the window, against MRDA X (m6_have X h). zlib 1.4 (mmap-port           ):
    the read leaves s8 = S, s11 = strm, s7 = sh(S) (reloaded at +0xefc after a checksum), and keeps s2 / s5
    (high_water's address, for the fin) *)
Theorem mid_readA : forall regs (regs0 : bvmap 5 word) m1 m X h,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGM regs h ->
  0 <= h < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_strstart X ->
  ds_strstart X + m6_have X h <= 2 * ws -> 0 <= ds_insert X <= 2 * ws ->
  (m6_have X h <> 0 -> RBOKA X (m6_have X h)) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xdc0)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0xf98)) : word) M s6a_rom)
    /\ DI m1 M (MRDA X (m6_have X h)) /\ AF M /\ SPLA M /\ FRMSA M regs0
    /\ getr R 24 = zw S /\ getr R 27 = zw strm /\ getr R 25 = zw 2147450880 /\ getr R 2 = zw SP
    /\ getr R 23 = zw (S / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (S + 5928)
    /\ getr R 18 = getr regs 18 /\ getr R 21 = getr regs 21 /\ K34A regs R.
Proof.
  intros regs regs0 m1 m X h HDI HAF HSPL HFRM HRM Hh Hai Hss0 Hss1 Hins HRB.
  pose proof HRM as (Q27 & Q25 & Q23 & Q9 & Q26 & Q2 & P20).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  pose proof HDI as (_ & (_ & _ & _ & Zs & _ & _ & _ & HC) & (Ews & _ & _)). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  apartF 0%nat 2%nat Ap02. apartF 0%nat 6%nat Ap06. apartF 2%nat 6%nat Ap26. unfold zsl_SIZE in Hstrm.
  assert (Hn : 0 <= m6_have X h <= h /\ m6_have X h <= cs_avail_in (ds_strm X))
    by (unfold DStA6a_O.m6_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
  destruct (Z.eq_dec (m6_have X h) 0) as [Z0|Z0].
  - (* have == 0 *)
    destruct (m6zA regs m1 m X h HDI HAF HSPL HRM Hh Hai Z0) as (R1 & Hms1 & A24 & A27 & Hfr1).
    exists R1, m. split; [exact Hms1|]. split; [unfold MRDA; rewrite Z0; exact HDI|].
    split; [exact HAF|]. split; [exact HSPL|]. split; [exact HFRM|].
    split; [exact A24|]. split; [exact A27|].
    split; [rewrite (Hfr1 25%bv eq_refl); exact Q25|]. split; [rewrite (Hfr1 2%bv eq_refl); exact Q2|].
    split; [rewrite (Hfr1 23%bv eq_refl); exact Q23|]. split; [rewrite (Hfr1 26%bv eq_refl); exact Q26|].
    split; [rewrite (Hfr1 18%bv eq_refl); reflexivity|]. split; [rewrite (Hfr1 21%bv eq_refl); reflexivity | k34A_chain].
  - destruct (HRB Z0) as (Hni & Hnl & Hw & Hcan & Had & Hti & Hib).
    set (n := m6_have X h) in *.
    rewrite Ein in Hnl, Hib.
    destruct (m6nA regs m1 m X h HDI HAF HSPL HRM Hh Hai Z0 ltac:(lia) Hni ltac:(lia))
      as (R1 & Hms1 & A24 & A27 & A9 & A8 & A20 & A22 & A10 & A11 & A12 & A1 & Hfr1).
    fold n in Hms1, A20, A22, A12.
    (* avail_in -= have *)
    set (st1 := cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)).
    set (M1 := wbytes m (zw (strm + 8)) (Z_to_le_bytes 4 (cs_avail_in (ds_strm X) - n))) in *.
    assert (HDI1 : DI m1 M1 (set_strm X st1)).
    { apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 m X st1 8 4%nat _ HDI
               (zsl_upd_avail_in s6a_segs m strm zp S (ds_strm X) _ Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
        subst st1; cbn; try reflexivity; lia. }
    assert (AG1 : agree_out [(strm, 112)] m M1) by (subst M1; strm_agree).
    pose proof (AF_strm_agree m M1 HAF AG1) as HAF1. pose proof (top_strm m M1 AG1) as T1.
    pose proof (SPLA_top m M1 HSPL T1) as HSPL1. pose proof (FRMSA_top m M1 regs0 HFRM T1) as HFRM1.
    assert (A2 : getr R1 2 = zw SP) by (rewrite (Hfr1 2%bv eq_refl); exact Q2).
    (* __asan_memcpy(window + strstart, next_in, have) *)
    destruct (call_amciw R1 m1 M1 (set_strm X st1) (ds_strstart X) (cs_next_in (ds_strm X)) (Z.to_nat n)
                ((waddr! (AddrA.f_deflate_stored + 0xe58)) : word) SP
                HDI1 HAF1 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia) A1 A2 A10 A11
                ltac:(rewrite A12, Z2Nat.id by lia; reflexivity) ltac:(rewrite Z2Nat.id by lia; lia))
      as (R2 & M2 & Hms2 & Hag2 & C10 & C2 & Hfr2 & HG2).
    set (bs := fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    set (w' := arr_upd (ds_window X) (ds_strstart X) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n)).
    assert (LB : Z.of_nat (length bs) = n) by (subst bs; rewrite fbytes_length; lia).
    assert (HDIw : DI m1 (wbytes M1 (zw (W + ds_strstart X)) bs) (set_window (set_strm X st1) w')).
    { apply DI_st_win_f; [exact HDI1 | lia | lia | | | ].
      - intros j Hj. apply Hib. lia.
      - subst w'. rewrite arr_len_upd. reflexivity.
      - intros i Hi. subst w'. cbn [ds_window set_strm]. rewrite Ein, (DStA6a_L.upd_slice_getA (ds_window X)) by lia.
        rewrite Z2Nat.id by lia. reflexivity. }
    destruct (win_postA m1 M1 M2 (set_strm X st1) (set_window (set_strm X st1) w') (ds_strstart X) bs regs0
                HDI1 HAF1 HSPL1 HFRM1 ltac:(lia) ltac:(lia) HDIw Hag2 HG2)
      as (HDI2 & HAF2 & HSPL2 & HFRM2).
    set (Xw := set_window (set_strm X st1) w') in *.
    (* the bytes just copied, for the checksum *)
    assert (Hrd2 : rdn s6a_segs M2 (zw (W + ds_strstart X)) (length bs) = Some bs).
    { rewrite (rdn_agree_out s6a_segs _ (wbytes M1 (zw (W + ds_strstart X)) bs) M2 (W + ds_strstart X) (length bs) Hag2);
        [| intros x Hx [Hin|[]]; cbn in Hin; unfold AM_STK in Hin; lia | lia | lia].
      pose proof (rdn_wbytes_hit s6a_segs bs M1 (zw (W + ds_strstart X))) as Hh'.
      rewrite u_zw_small in Hh' by lia. apply Hh'. lia. }
    assert (EbZ : bZ bs = arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n).
    { subst bs. rewrite bZ_fbytes_slice; [| intros i Hi; apply Hib; lia].
      unfold arr_slice. rewrite Ein. reflexivity. }
    (* the model: the read and the tail's state *)
    assert (Hrn : rb_nA X n = n) by (unfold rb_nA; destruct (Z.ltb_spec n (cs_avail_in (ds_strm X))); lia).
    assert (EMR : forall st2, ds_strm (set_strm Xw st2) = st2 ->
              st2 = (if ds_wrap X =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n))
                     else if ds_wrap X =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n))
                     else st1) ->
              MRDA X n = set_insert (set_strstart (set_strm (set_strm Xw st2) (DStA6a_A.rb_ioA (ds_strm (set_strm Xw st2)) n))
                                                  (ds_strstart (set_strm Xw st2) + n))
                                    (DStA6a_P.m7_ins ds (set_strm Xw st2) n)).
    { intros st2 _ Est2. unfold MRDA. rewrite (proj2 (Z.eqb_neq _ 0) Z0). cbn [negb].
      rewrite (read_buf_win_eqA X (ds_strstart X) n Hw), Hrn, (proj2 (Z.eqb_neq _ 0) Z0).
      subst st2 Xw w' st1. unfold DStA6a_A.rbx_csA, DStA6a_P.m7_ins. rewrite <- Ews. cbv zeta.
      destruct (ds_wrap X =? 1); [| destruct (ds_wrap X =? 2)]; kref. }
    (* the registers the rest reads, through the copy *)
    assert (B24 : getr R2 24 = zw S) by (rewrite (Hfr2 24%bv eq_refl); exact A24).
    assert (B25 : getr R2 25 = zw 2147450880) by (rewrite (Hfr2 25%bv eq_refl), (Hfr1 25%bv eq_refl); exact Q25).
    assert (B26 : getr R2 26 = zw (S + 5928)) by (rewrite (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); exact Q26).
    assert (B23 : getr R2 23 = zw (S / 2 ^ 3 + 2147450880)) by (rewrite (Hfr2 23%bv eq_refl), (Hfr1 23%bv eq_refl); exact Q23).
    assert (B27 : getr R2 27 = zw strm) by (rewrite (Hfr2 27%bv eq_refl); exact A27).
    assert (B9 : getr R2 9 = zw (strm / 2 ^ 3 + 2147450880)) by (rewrite (Hfr2 9%bv eq_refl); exact A9).
    assert (B8 : getr R2 8 = zw (W + ds_strstart X)) by (rewrite (Hfr2 8%bv eq_refl); exact A8).
    assert (B20 : getr R2 20 = zw n) by (rewrite (Hfr2 20%bv eq_refl); exact A20).
    assert (B22 : getr R2 22 = zw n) by (rewrite (Hfr2 22%bv eq_refl); exact A22).
    assert (B18 : getr R2 18 = getr regs 18) by (rewrite (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); reflexivity).
    assert (B21 : getr R2 21 = getr regs 21) by (rewrite (Hfr2 21%bv eq_refl), (Hfr1 21%bv eq_refl); reflexivity).
    (* +0xe58: the wrap test *)
    destruct (m3A R2 m1 M2 Xw n HDI2 HAF2 HSPL2 B24 B25 C2 B27 B8 B20 Hw Had ltac:(lia)
                ltac:(change (0 <= W + ds_strstart X < 2 ^ 63); lia))
      as (R3 & Hms3 & B & B23z & Hfr3).
    unfold DStA6a_P.m3_pc, DStA6a_P.m3_ra in Hms3, B.
    assert (Hn2 : 0 < n <= 2 * ws) by lia.
    (* the registers through m3A's frame [1; 10; 11; 12; 19; 23] *)
    assert (D24 : getr R3 24 = zw S) by (rewrite (Hfr3 24%bv eq_refl); exact B24).
    assert (D25 : getr R3 25 = zw 2147450880) by (rewrite (Hfr3 25%bv eq_refl); exact B25).
    assert (D26 : getr R3 26 = zw (S + 5928)) by (rewrite (Hfr3 26%bv eq_refl); exact B26).
    assert (D2 : getr R3 2 = zw SP) by (rewrite (Hfr3 2%bv eq_refl); exact C2).
    assert (D27 : getr R3 27 = zw strm) by (rewrite (Hfr3 27%bv eq_refl); exact B27).
    assert (D9 : getr R3 9 = zw (strm / 2 ^ 3 + 2147450880)) by (rewrite (Hfr3 9%bv eq_refl); exact B9).
    assert (D20 : getr R3 20 = zw n) by (rewrite (Hfr3 20%bv eq_refl); exact B20).
    assert (D22 : getr R3 22 = zw n) by (rewrite (Hfr3 22%bv eq_refl); exact B22).
    assert (D18 : getr R3 18 = getr regs 18) by (rewrite (Hfr3 18%bv eq_refl); exact B18).
    assert (D21 : getr R3 21 = getr regs 21) by (rewrite (Hfr3 21%bv eq_refl); exact B21).
    Local Ltac ck_tail Hfr4 Hfr5 Hfr6 E23 :=
      lazymatch goal with D24 : getr ?R3 24 = _ |- _ =>
        split; [rewrite (Hfr6 24%bv eq_refl), (Hfr5 24%bv eq_refl), (Hfr4 24%bv eq_refl); exact D24|];
        split; [rewrite (Hfr6 27%bv eq_refl), (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 25%bv eq_refl), (Hfr5 25%bv eq_refl), (Hfr4 25%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 2%bv eq_refl), (Hfr5 2%bv eq_refl), (Hfr4 2%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 23%bv eq_refl); exact E23|];
        split; [rewrite (Hfr6 26%bv eq_refl), (Hfr5 26%bv eq_refl), (Hfr4 26%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 18%bv eq_refl), (Hfr5 18%bv eq_refl), (Hfr4 18%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 21%bv eq_refl), (Hfr5 21%bv eq_refl), (Hfr4 21%bv eq_refl); assumption | k34A_chain]
      end.
    destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1]; [| destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2]].
    + (* wrap 1: adler32 *)
      change (ds_wrap Xw) with (ds_wrap X) in Hms3, B. rewrite W1 in Hms3, B. cbn [Z.eqb Pos.eqb] in Hms3, B.
      cbv beta iota in Hms3, B.
      destruct (B (or_introl eq_refl)) as (B10 & B11 & B12 & B1 & B19 & B23' ).
      destruct (call_adlW R3 m1 M2 Xw (ds_strstart X) bs ((waddr! (AddrA.f_deflate_stored + 0xebc)) : word) HDI2 HAF2
                  ltac:(apply ret_ok_even; reflexivity) Hrd2 ltac:(lia) ltac:(lia) ltac:(lia)
                  (Hcan W1) Had B1 D2 B10 B11 ltac:(rewrite LB; exact B12))
        as (R4 & M3 & Hms4 & E10 & Hfr4 & Hag4 & HG4).
      destruct (ck_postA ADLER_FR6A m1 M2 M3 Xw regs0 ltac:(unfold ADLER_FR6A; lia) HDI2 HAF2 HSPL2 HFRM2 Hag4 HG4)
        as (HDI3 & HAF3 & HSPL3 & HFRM3).
      set (v := adler32_upd (cs_adler (ds_strm Xw)) (bZ bs)) in *.
      pose proof (adler32_model_canon (cs_adler (ds_strm Xw)) (bZ bs)) as ((V0 & V1) & _).
      assert (Hv : 0 <= v < 2 ^ 64) by (unfold v, adler32_upd; lia).
      destruct (m4A R4 m1 M3 Xw v HDI3 HAF3 HSPL3
                  ltac:(rewrite (Hfr4 24%bv eq_refl); exact D24) ltac:(rewrite (Hfr4 25%bv eq_refl); exact D25)
                  ltac:(rewrite (Hfr4 2%bv eq_refl); exact D2) ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                  ltac:(rewrite (Hfr4 23%bv eq_refl); exact B23') E10 Hv)
        as (R5 & Hms5 & E23 & Hfr5).
      pose proof HDI3 as (_ & (_ & _ & _ & Zs3 & _) & _).
      pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 M3 Xw (cset_adler (ds_strm Xw) v) 96 8%nat v HDI3
                    (zsl_upd_adler s6a_segs M3 strm zp S (ds_strm Xw) v Zs3 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                    ltac:(reflexivity) ltac:(reflexivity) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia)
                    ltac:(lia) ltac:(lia)) as HDI4.
      set (M4 := wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) in *.
      assert (AG4 : agree_out [(strm, 112)] M3 M4) by (subst M4; strm_agree).
      pose proof (AF_strm_agree M3 M4 HAF3 AG4) as HAF4. pose proof (top_strm M3 M4 AG4) as T4.
      pose proof (SPLA_top M3 M4 HSPL3 T4) as HSPL4. pose proof (FRMSA_top M3 M4 regs0 HFRM3 T4) as HFRM4.
      set (Xa := set_strm Xw (cset_adler (ds_strm Xw) v)) in *.
      (* +0xf00 *)
      destruct (m7A R5 m1 M4 Xa n HDI4 HAF4 HSPL4
                  ltac:(rewrite (Hfr5 24%bv eq_refl), (Hfr4 24%bv eq_refl); exact D24)
                  ltac:(rewrite (Hfr5 26%bv eq_refl), (Hfr4 26%bv eq_refl); exact D26)
                  ltac:(rewrite (Hfr5 25%bv eq_refl), (Hfr4 25%bv eq_refl); exact D25)
                  ltac:(rewrite (Hfr5 2%bv eq_refl), (Hfr4 2%bv eq_refl); exact D2)
                  ltac:(rewrite (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); exact D27)
                  ltac:(rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact D9)
                  ltac:(rewrite (Hfr5 20%bv eq_refl), (Hfr4 20%bv eq_refl); exact D20)
                  ltac:(rewrite (Hfr5 22%bv eq_refl), (Hfr4 22%bv eq_refl); exact D22)
                  Hn2 ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia))
        as (R6 & Hms6 & Hfr6).
      destruct (m7_postA m1 M4 Xa n regs0 HDI4 HAF4 HSPL4 HFRM4 ltac:(lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia))
        as (HDI7 & HAF7 & HSPL7 & HFRM7).
      exists R6, (DStA6a_P.m7_mem S p zp ds M4 Xa n). split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
        eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5 | exact Hms6]. }
      split.
      { eapply DI_eqst; [exact HDI7|]. symmetry. apply (EMR (cset_adler (ds_strm Xw) v) eq_refl).
        subst v. rewrite EbZ. reflexivity. }
      split; [exact HAF7|]. split; [exact HSPL7|]. split; [exact HFRM7|].
      ck_tail Hfr4 Hfr5 Hfr6 E23.
    + (* wrap 2: crc32 *)
      change (ds_wrap Xw) with (ds_wrap X) in Hms3, B. rewrite W2 in Hms3, B. cbn [Z.eqb Pos.eqb] in Hms3, B.
      cbv beta iota in Hms3, B.
      destruct (B (or_intror eq_refl)) as (B10 & B11 & B12 & B1 & B19 & B23').
      destruct (call_crcW R3 m1 M2 Xw (ds_strstart X) bs ((waddr! (AddrA.f_deflate_stored + 0xef0)) : word) HDI2 HAF2
                  ltac:(apply ret_ok_even; reflexivity) Hrd2 ltac:(lia) ltac:(lia) ltac:(lia)
                  Had B1 D2 B10 B11 ltac:(rewrite LB; exact B12))
        as (R4 & M3 & Hms4 & E10 & Hfr4 & Hag4 & HG4).
      destruct (ck_postA CRC_FR6A m1 M2 M3 Xw regs0 ltac:(unfold CRC_FR6A; lia) HDI2 HAF2 HSPL2 HFRM2 Hag4 HG4)
        as (HDI3 & HAF3 & HSPL3 & HFRM3).
      set (v := crc32_upd (cs_adler (ds_strm Xw)) (bZ bs)) in *.
      pose proof (crc32_upd_range (cs_adler (ds_strm Xw)) (bZ bs) (proj1 (Forall_forall _ _) (bZ_range bs))) as Vr.
      assert (Hv : 0 <= v < 2 ^ 64) by (unfold v; lia).
      destruct (m5A R4 m1 M3 Xw v HDI3 HAF3 HSPL3
                  ltac:(rewrite (Hfr4 24%bv eq_refl); exact D24) ltac:(rewrite (Hfr4 25%bv eq_refl); exact D25)
                  ltac:(rewrite (Hfr4 2%bv eq_refl); exact D2) ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                  ltac:(rewrite (Hfr4 23%bv eq_refl); exact B23') E10 Hv)
        as (R5 & Hms5 & E23 & Hfr5).
      pose proof HDI3 as (_ & (_ & _ & _ & Zs3 & _) & _).
      pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 M3 Xw (cset_adler (ds_strm Xw) v) 96 8%nat v HDI3
                    (zsl_upd_adler s6a_segs M3 strm zp S (ds_strm Xw) v Zs3 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                    ltac:(reflexivity) ltac:(reflexivity) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia)
                    ltac:(lia) ltac:(lia)) as HDI4.
      set (M4 := wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) in *.
      assert (AG4 : agree_out [(strm, 112)] M3 M4) by (subst M4; strm_agree).
      pose proof (AF_strm_agree M3 M4 HAF3 AG4) as HAF4. pose proof (top_strm M3 M4 AG4) as T4.
      pose proof (SPLA_top M3 M4 HSPL3 T4) as HSPL4. pose proof (FRMSA_top M3 M4 regs0 HFRM3 T4) as HFRM4.
      set (Xa := set_strm Xw (cset_adler (ds_strm Xw) v)) in *.
      destruct (m7A R5 m1 M4 Xa n HDI4 HAF4 HSPL4
                  ltac:(rewrite (Hfr5 24%bv eq_refl), (Hfr4 24%bv eq_refl); exact D24)
                  ltac:(rewrite (Hfr5 26%bv eq_refl), (Hfr4 26%bv eq_refl); exact D26)
                  ltac:(rewrite (Hfr5 25%bv eq_refl), (Hfr4 25%bv eq_refl); exact D25)
                  ltac:(rewrite (Hfr5 2%bv eq_refl), (Hfr4 2%bv eq_refl); exact D2)
                  ltac:(rewrite (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); exact D27)
                  ltac:(rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact D9)
                  ltac:(rewrite (Hfr5 20%bv eq_refl), (Hfr4 20%bv eq_refl); exact D20)
                  ltac:(rewrite (Hfr5 22%bv eq_refl), (Hfr4 22%bv eq_refl); exact D22)
                  Hn2 ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia))
        as (R6 & Hms6 & Hfr6).
      destruct (m7_postA m1 M4 Xa n regs0 HDI4 HAF4 HSPL4 HFRM4 ltac:(lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia))
        as (HDI7 & HAF7 & HSPL7 & HFRM7).
      exists R6, (DStA6a_P.m7_mem S p zp ds M4 Xa n). split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
        eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5 | exact Hms6]. }
      split.
      { eapply DI_eqst; [exact HDI7|]. symmetry. apply (EMR (cset_adler (ds_strm Xw) v) eq_refl).
        subst v. rewrite EbZ. reflexivity. }
      split; [exact HAF7|]. split; [exact HSPL7|]. split; [exact HFRM7|].
      ck_tail Hfr4 Hfr5 Hfr6 E23.
    + (* wrap 0: no checksum *)
      assert (W0 : ds_wrap X = 0) by lia.
      change (ds_wrap Xw) with (ds_wrap X) in Hms3. rewrite W0 in Hms3. cbn [Z.eqb Pos.eqb] in Hms3. cbv beta iota in Hms3.
      destruct (m7A R3 m1 M2 Xw n HDI2 HAF2 HSPL2 D24 D26 D25 D2 D27 D9 D20 D22
                  Hn2 ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia)
                  ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia))
        as (R6 & Hms6 & Hfr6).
      destruct (m7_postA m1 M2 Xw n regs0 HDI2 HAF2 HSPL2 HFRM2 ltac:(lia) ltac:(subst Xw st1; cbn; lia)
                  ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia)
                  ltac:(subst Xw st1; cbn; lia))
        as (HDI7 & HAF7 & HSPL7 & HFRM7).
      exists R6, (DStA6a_P.m7_mem S p zp ds M2 Xw n). split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms6]. }
      split.
      { eapply DI_eqst; [exact HDI7|]. symmetry.
        replace Xw with (set_strm Xw st1) by (subst Xw; reflexivity).
        apply (EMR st1 eq_refl). reflexivity. }
      split; [exact HAF7|]. split; [exact HSPL7|]. split; [exact HFRM7|].
      split; [rewrite (Hfr6 24%bv eq_refl); exact D24|]. split; [rewrite (Hfr6 27%bv eq_refl); exact D27|].
      split; [rewrite (Hfr6 25%bv eq_refl); exact D25|]. split; [rewrite (Hfr6 2%bv eq_refl); exact D2|].
      split; [rewrite (Hfr6 23%bv eq_refl), (B23z W0); exact B23|]. split; [rewrite (Hfr6 26%bv eq_refl); exact D26|].
      split; [rewrite (Hfr6 18%bv eq_refl); exact D18|]. split; [rewrite (Hfr6 21%bv eq_refl); exact D21 | k34A_chain].
Qed.

End Walk.
End FXG.
