(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the loop head's end: last = (flush == Z_FINISH && len == left + avail_in), spilled at SP + 224, and the call _tr_stored_block(s, 0, 0, last) (b2eA). Kit: DStA6a_1's (               ). *)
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
Ltac2 kr_t_DStA6a_3 () := KReplay.lz_vm "#$_8I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DStA6a_1?DSTORED_FRAME6a!t'p<!t',6a!vF25Logic3and00C9!tCT2E17BitsLib2BR!u+g6Segs6a8s6a_segs!{F>Z!zyI1!xirFdC56Stdlib6ZArith6BinInt1Z3mulC!{mr>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9x;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8_hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Bwh!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LiB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#IC:1!#W$;:comparison!t2>7!sL%eK!#Wo@1I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#[A<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#c<-!sF81!t@A=!t@0C!zI<4find!vgE3!#Nrqapart_ij!tg6;ZifyClasses;rew_iff_rev!#?b2Peano2lt!siB5mkrelI!#M/?0!#6==6inj_lt!y_I5!#R}YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#c%X3D6S@!#FI,_free:zr_!#>#$sK!tAA1!#E1_Acells_write_other!#3sE5!sJF3!#8uA!#3F6!#8u:2!xnD5Psatz06!sOK!tLO!#6-E5!sIE7!{&I!#8:F6!#`>8or!#9@7!uv85!sOK7!#BtaA!#T4,!#Ac%!swa8zsl_SIZE!#L|78eq_ind_r!sD86!sD%!#`V<to_na!#KLs9!#KL$p!#Fa[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#SJZ7RomRead<wr_ok_!#c6^!sq':!sq%reflC!#y^?;bv_unsigned!#I\qrom!sL%!#VZa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[%s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!vHe!#|;&33FXG4Walk=!z#%!#jf$A!xD`=!#\o$!zy'!#o-UStoreOk<!tb&growsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#muh!$#V%6HREGSA!u>V8PropExec4getrK!$-|C1!#T<7!#T|$1!#5'@4BvWf!#Z~<div!#w]9x00I!x[U4LibA5ExecF7mstepsF00!v@`mks!#dwg!$&O%7s6a_rom!|;y5last!|3Z9!#v^$Tac6reg!#\s4!#PK22!#:Bp5dsh_K!#>Gg!sz&A6a6dka_hiC;!s|a7!#D4%:HIGHMEM_LO!usq9dsh_flush!#Q@59SatDivModCZ_div!#^`%!#_w&!wl<and!#~H=eqbK!#P096Forall01I!#6lX!y_%8sideco!$4`\!sn+c_denot!{=c3mkE!vL<3app!|FdNoVa!#}>Z!sm,2F0!uadF0'!w;`9scs!w<i=!yc%_of_rev!#my?3!t:Y!$+G-edK!sjc4e!#aO$!sni1!snj3!snj:!x>c7pins_okI!t^i0!xbevv!uJc8vb_go!}qf8f!sokrg!so%!#7%_6!#_b$!w'X!#B$,6acc_in!uJY7!tY%F7accs_ok!sla8run_accs!#Gpo4dsC!#Alc;entry!$Lt$!u[a<symexF!#lQ$K!xo_9sym!$NV%!#=c`6s!uT$!#HbW!t]8!#>R`3run!$Pv=N00!#K\@5bv_eq!tQ`7reg!{6]!vu+_reg!#34c7changed!sndsr_pins!uJ`5sr_id!v5ainv!vyc4s_pc!sh`9mem!#A:^!v-+_lo!$$^:x01!#g$;tra!wQb6s!$@]$3!{r%7tactics<f_equal_hel!#Fsc:!#P;$_sub!#kTJ!#}->3Pol01".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_2.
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
  ltac2:(KReplay.run1z (kr_t_DStA6a_3 ()) [] "#'`4p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007iS1Af4f3f2O<g009CS1Bg009^S1Cg00:_S1Dg00<3S1E!uR5<QS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=6S1M!vP:Q1@O6S1N!vu1g00>GS1Og00>dS1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@CS1S!wiFQ1@Q1Af5f4g00ATS1Tf3!xR$BnS1U!s2&DFS1V!s2&E^S1Wf3O1O?!t8%G6S1XQ!y;$GPS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HjS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JGS1[g00JcS1\!u,&AO2S1]f3O2Q!sB$K@S1^!u<$K]S1_g00L=S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00L]S1af8g00M_S1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00Nc!uEC5flushp,2ra!uR-p,2HHO<g00P:!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QSS1cQ1Df@g00RVS1dp,1pO!#5}$!#4k$S^S1eg00T=S1f!s8$T\S1g!vA$Tf?O1!ua$UnS1h!s:/O7!w&$!t'+W@S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9XFS1l!t#'jQ!se,V!se1V!se-g00YLS1m!sj'ZWS1n!sj%!vm&1SQ1W!sX$6!sV%[]S1o!sV$!sH$!sD'4!sD%\fS1p!sA23!sA%^BS1q!x#MAf@!sg'<g00_WS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`iS1sf[O1Q1B!sn%!s3&g00b@S1tg00cGS1u!tyBWfZO1O8f\f[O!#Lw%dYS1vf[Q!#\}'@O2S1wQ1@O3Q19g00e]S1xQ1XQ1;!u4%f0O1g00f6S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fXS1}g00gfS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i?S21!s`+O2O1S22g00jZS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l7S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lU!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00n0S2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nMS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00niS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1106S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/1<S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012AS2{!$AW3!$G;<!$H:42!#9C,5O1S2|!#944S2}O6!uH1Q1R!tu&g!tu&e!tu%dO3S2~p+01f!$BpN2}!tk92RO1S30O1S3!t_/32!tL&h!tL533Q2~Q1T!tR%1Q1U!s0+V!s0+W!s0&O?S3!#r0$!#B^$Y!sH+!$>V8!sE+!$>Y5!sB+!$>\0S35O2g012\!#?qS2}Q32p,2HH!w0$!t/$!ud$!ub$p+01`g0146S36!#A=2f!vH$2S37O1S38!#;#&_Q37!s>%9Q!s[&:!v^%2S3:O1S3;!sQ-!s7$<O2S3=Q36Q25O1S3>!sG&26O2S3?g014[S3@Q1jQ2NO2S3AQ!#?=%jO2S3!#E9'NO2!s?&2OO2!#^H$S3C!s/'D!tF'!s\$Eg015CS3Fg015_S3G!t,%f1O3pB0000i212HapB0121S3HQ3EQ3F!t9'!t-+pB1!sF$If1g016CS3Jg016]g017C!t<'O2Q3BeS3KO1S3LQ3C!x=$=g017dS3Mg018DS3NO1Q1>Q3NO1g0190S3O!sK%9NS3PQ1=f!xZ$Q!t8$9lS3RQ1=O1O4S3Sg01:JS3T!s8$g01:hS3Ug01;LS3V!s;'<7S3Wg01<VS3XQ3Xg01=6S3Yg01=VS3ZQ!sQ&Q3WQ!sG$Q!sB$>:S3[!tX%>eS3\!s1%?HS3]!u>$3O2S3^g01?kS3_Q1=Q3!tw$`O3S3ag01@NS3bQ!sT&!#D{%2S3cO4g01A5S3dO7Q1yQ3XO1Q!tU9Q!tP$Q!tK$Q3^Q!t6%2}O2S3eO3S3fQ3bQ3cO4Q3dO7S3gO8g01AU!ss,YO2S3hg01B7f0f2Q!wo$BiS3ig01CIS3jO2Q1XQ!s6%if0f!w~$jO3dg01DU!t?$9f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__x2!s4$6!x|%Q1[Q1\f0!v\$f!#E0&\f1!u]$f2!z005!s+$6f0p+01l!~&$p!#7i$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!tg%!#3G&O2S3l!~@&eQ38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!{c-!x7$MQ!{\/Q!{W$Q3Qf1Q!{W%!yq$mO4Q!{@&Q3U!y49!yK>g01E4S3n!yP'cO3S3oQ!zP,F!zP+p!yU+q!zN,qO8Q3hQ3k!xX%!xL%!xC%!x;%!x3%i2=4__x3!s4$=!uZ,!$Nn$0f!t/$r!yj$!s9%1f2O2!uX%s!xH5!s+$=f0!#<E%_!#6G+kO2O1S3t!xh%+01`O!x8%7!x8%!xD/!x;%!x2%!x&%OCQ2{Q34Q35Q2{!$84$Q2~!$H1D!#8A&!$H4+!s8+!$?Z,!sq$!$@=8!sg4!s8,O7S3u!sj1!$9l8!sj4V!sj0v!sj$m!sj'!$4c5!sU'6S3w!sS$o!sS%!sJ$!sF-4S3x!sF$p!sC63S3y!sC$q!#?_I32Q!#>r%!sj+<S3z!#q-,!s=&!#?1A5S3{O2S3|O2S3!}/$~O2S40O2S41O2g01EWS42!#>D]Q1fQ1kg01FnS43g01GYS44!s<%O2Q3Bg01H1S45g01HVS46Q1=Q44Q1_Q2Ug01I5S47Q1fQ29Q3JQ1=Q29O2S48!x4$j!s:&1jO2S49O<!#35G!#3+3!#;>$!~r,!#9$?_!tS,:g01IWS4;!s<&!tU%<!~S&!~C;Q3Bf0!|oN4Q43!v1$k!$V`&!s%2kO1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4C!#@X$!#[?+4O1S4DO1S4EO2S4FQ45Q!wC1Q47!w&&49Q4CQ4E!w3&!sX%G!w3~!w3+4<Q!v{+!tE%H!v{C4F!v{QO@g01J>S4Ig01KES4Jg01Ka!x=$=O2S4KQ1fg01LAQ2}!{c%2sp!{h1O6S4Lg01MTS4M!s`%Q29Q29O4S4NO4S4OQ4JQ4KQ1kQ4LQ4NO4!|l$N4S4PQ1Dp!#J6$!#61Fg!#613!s8$p!#H7/UQ!#H,4g!#H,%4QO1S4R!#GZ+!s7%SO2S4T!#H0/fO2S4UO1S4V!sT-U!sl%W!|m~!uw'O2S4XQ3bQ4X!xeC1[!vT,!sc'!xwCS4Y!xz/S4ZQ4RQ4TQ4VQ!uV=p-0Q!#?Q6PQ1=f!u%$[!#?DAg01OCS4\!#?`SQ4:!{v$^!v+&g01OgS4]!sX7f3O6S4^!#G/J4:Q3b!t$,S4_!#@4Bi2>4__p!#EW$>!v4&1B!#MG$f0!#EI+29!v5%`!#?{3>f0Q2X!{^+fMO3!wxA!wu/!wrC@!#5D&7O1S4aO2S4bQ!#OB'4a!#OB+JQ1j!s7$S4c!#OM'4d!s/'e!#Nh%!#O8$4a!#O8+!#O2%4f!#O2/!sk,!#O2%4gQ3LQ4df4Q3KO1S4h!y],1!#Nv%PKS4iQ3Ng01PkS4jg01QWS4k!sD%R@S4l!sR$kO2S4mQ!s?$Q!s:&!$hB%2S4n!s9'!}q$oO3S4pO3S4qg01RiS4rO2!zw'O3S4s!#GO2!s+%mf2!}k'O4f!}w+O4S4t!#G_B!{<:!zb:5O6S4u!~pB!#H7%g01SUS4v!uo$<!#H:&4O2S4wO3S4xO3Q3bg01T8S4y!sL&11Q2M!uc%z!{A&O7S4{!{{,!#IvTQ3cg01T[S4|Q4x!#4G&!#P}H!#JS&!u=&XQ3cO3O3S4}Q3bQ!u,,8O3S4~!}C'50O8!#JSH!#JK$!}I1!s%%Bf3!#JY&!#nc$f!#yj$!#mm%51!#[[$f!$6=%f3O2S52O!s['!s=%!#6X$f!$sI$!{N0!#K47!~C,V!#]4+!#:l-21!#:l$!~_'PfqO6!~a%i2?!#Pd$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/OL!}D0!{{;!#PX&!|%/!|5:!|2Z!yPAe!#Po,5O2S53!z8'!|j:4O6S54!zX/!{QW\Q1=Q53Q3`!|m$!#8p+!s}+4_!z[P>S55!zX-!#76$}f1!#W8$!#WI%2!#[8$56!#9:,2!z+B>S57f0Q2P!#Wc'mfUp+01bO!#WO$!#9LGS58!yFB4bQ4eQ4fQ!#7}&Q!#7v3!y[6Qf!#6c33!yT-!s2-!yV\!#6GC!yS$4DO2S59Q3bQ!#5i,!y;aoQ3bQ59!#5aP!s[$!#5:'!#57VS5:!#5:6f!#5'&Q3s!#4l&!#4}$;!#4bKS5!$'N&}!ye$O2S5=!#Y14oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5>!z;B1=!s%34iQ3NQ4j!#>Q/4?O2S5?!s:1>O2S5@!s:'mQ4nO3S5AO3S5BO3S5CQ4rO2!sw3!sl3=O2S5DQ4oO3S5EO3Q!#?;15FO3!#6@8PQ1=f4O2S5Gf2!s5&5O2S5H!#6=$!sL%!{m%f3!s\06O2S5If6!|4/S5JO4S5K!#H;DUBS5L!{=V!#=C$!#gH$!|J$2SO2S5MQ3eO3S5N!s-$!#G]05O!#>?P!#@V'GO2S5PO3S5QO3S5R!|`$N!#@A+5S!#@AaQ4|Q5Q!}Y4U!v6\pQ4wO3S5T!ty$M!ux+U!#9gfM!#9g+!#dr'5V!t$+!x=W!#BA$!su+!sSA!uL%!xF-W!#4Q$S5X!#4XPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%!#i<,!s%'g01UfS5Y!#4s$Q1\f5!#j=$5Z!#l1$0!#fz'!#CZ&4O2O2Q5Z!#CZ$[!#CZ1!||$\!#CZ'4!s7%]f7O2S5!$49$\f8!#<j%_!sD%`Q!tO'f4!#D2-5O2O2f6!tP+6!sl%a!~@%b!#6e3!#6qBA!s+$B!s+$C!#hu'!#Dc'!#hm%!#XY/m!#Dk06fmp+01`p+01aO:!#7/,!#[E<@i2D1A!s3$DQ2{Q3uQ41Q!#cxc4=!#`B&fQ4=!#Px'!#_b%!$:Z$5cO2S5d!#__9fQ29Q48Q4=Q5c!#__%!sX%e!#__~!#__':!#__+!tE%f!|F+!#Yx95d!#c\W4=Q!#b|&5c!#`s$5g!v39!v&%5e!#bl%!#ba~!#ba+5fQ4;Q!#bVD5g!#bVRQ4IQ!#aO'4=!#aO+Q!#aJ-!#ob<g!#ob3!#a@5Q!#LlF!#e{c3bQ!#imD1[!u;$j!#`#D!vH/S5h!#_|]!#_rC!#Gs;_Q!#^{/!#^ND!#Ej&i!#^I+!#L#$!#^I&!#^?6S5jf0Q2\!xV+fI!#^Bm!#KqG!#Dn1!#\J%g01V@S5!s1'i!sT$jO2S5lQ4nO3Q4oO3!#D+5m!wA,!#[rD{!#@be4w!#K=P!#B_4!#Yx$5n!#KV/S5o!#Yjc!#YJ+f3!#Y?,5!#Y3NS5pf0Q2Z!#Y64U!#Y6,!yS'Lfm!#KH`Q58Q!#KKd!#JR'!yV$Q5lQ5@O3Q5A!yI,5FO3S5q!yD+!#I>CQ!#G$hP!xN+r!suC!#FHD!#Eha!z1%!#Eh+!#E;+s!z:VA!#E'$!#D{:Q!#D<+f5O3Q5^Q!#Cb05\!#CV%!#CCbS5t!#CFCU!#CF,!z{'6fi!#CFT!s-$!#CA$vQ40!#CAe>!#CA,>!#CA+QO2S5u!#C4B>Q1Q!$#z&!sX$v!#C4~!#C46!tE%w!#@=Cu!#C4X>!#C4'1Q!#C4%x!#C49!v&$5v!#C4~!#C44w!#C4Ix!#C4`>!#C49!$3+<g!$3+3!#C45MQ!#@|HQ5iQ!#>x$a!tB+fE!#>x~!#>x5!#>&,!#[-/!#Z`%2Q3m!#j6g!#c^B!#X{$!#cSM!#8I,!#=|XQ!#='$^!$M&+!xY/!#='&!w^'Hfi!#='~!#=';!#<L,!#o045Hf4!#o0;5J!wsE!#;79!#^?T53O3!#[1$!#^-,!#>%f3!#DG2!#<Ee!#:y,Z!#:y9V!#:y,!xq'6fe!#:y_wQ3~!#:ye@!#:y,@!#W</GO1S5yO2S5z!#;%B@Q5y!#W7&!sX${!#W7~!#W77!tE$|!#82Cz!#;%X@!#W7+y!#;%%}!#;%9!v&$5{!#;%~!#;%4|!#;%I}!#;%`@!$9`/WR!#;'+!$FE9g!$]#$!#:l+I!$Fy$!s\DO6e!#;;P!st,f=!#;;O2fe!#;?_!#V]l^!#5}I!$D]%gO2O3S5~!#;0;!yH@~!#vi1!#WoF!#Wl'f1!#h2'2gO2S60!#v]&!$PE%!s=$!$4d2!$7G,f!wt,@!wt0!#;OT1!$tN/g01XcS61O2S6!tO%eQ5!$a-%!zH$!s7$>!s\%!s7$Q3<O2S63!sS&!#<@L!#R?'5B!#u|8@Q!#uc5O3S64!#A[B!#<}$G!#<}-S65O4S66f1Q!$VkF!#u3h30O2S67!#u3$68!#u34!y{G68!#=Yi!tm%cQ3pO3S69!t&$7!#=g2!#sg\67!#sg+c!#>f3!#TzV~!sr1!sS@!uF%!vw+!#UL$!#@$TQ!#Ct/!#s,,3!#s,$6:!s-&;!#s0&60Q6:!}r'5;f4!$0@'5!$`t$3O2!#Uj+3!~8$!sK'5]!$7^$!#UkL!#Aa&!#AW'!~e'6!#AC,7!~o-!#7_<!tb%6!#ME$!uB&3!%$K,O2eO>!sR$!#Ag$xQ3}!#AgeB!#Ag,B!#Ag/5O1S6<O2S6=!#AgBBQ6<!#Ag%!sX%>!#Ag~!#Ag6!tE%?!#>pB6=!#AgXB!#Ag'6<!#Ag$6@!#Ag9!v&$6>!#Ag~!#Ag36?!#AgH6@!#Ag`B!#Ag/YkQ1}Q20Q1}!$a|%!$we$i!$we%!#Ad&O3!%-O-!$Tg6f0O2S6A!#V:$!s3%BO7i2E1!$rk$Eg01ZI!%>j'!#B3&1S6C!tK+!tH%!t7=6AQ6BO7!sv%p+01EQ20f[O6!se,h!se>2q!#X$%2!tm$DO7!#Xd+i!s^A6!sK$!$x7$f0!$Vv5h!$Vv%6EO1S6!$M;&1_Q6E!s>%G!$Vs/gO2S6HO1S6I!sQ-H!sQ%JQ!$Ta0Q6FQ6GQ6IQ6J!#EMDr!u@,f9!#ENO!t5A!#YcC!{e4S!#EMY54!#;cAo!|9$!#E7550!$C&N!$C#-f!~x$3r!#Dd2!$+z,2!$J-4!#9G0>f0Q2pQ2q!wH-<!$m|/!#DzT!xiH5Q!$DC2nfVp+01c!$DCN!xnYQ5:Q5<f0Q!$>x520!$>x&1fYp+01e!#\Qa!tpA!#\H1!#FS9!$=-$!#\6,!$=%85Hf5!#Fj-K!$F2F!#\]Zo!#\G:5X!#[QZ!v+3!#BX-4!#BP%L!$6_'S6MQ1[Q3rQ6L!{f-3f4O2S6Nf5!#Ba'6!#Ba$4!#Ba0!|5-4O2O2S6O!sZ+^f5f6O2S6P!#ByR!#qf$!$wt6lO2O1S6Qp+01m!}$17p+0!#:c$bO8!z+-!#]Z=i2F2Zi!s4$FQ6C!#9H$o!#;T+!%4;&f!#;T$eO3S6!%~{'!#7u$1O4e!sg$!#C`$yQ3|!#C`eA!#C`,A!#C`-2KO1S6SO2S6T!#C`BAQ6S!#C`&!sX$U!#C`~!#C`7!tE$V!#@iCT!#C`XA!#C`+S!#C`%W!#C`9!v&$6U!#C`~!#C`4V!#C`IW!#C``A!#rL8!%KQ+!#@f24S!v>$J!$/d$Ze!%}W$1[E!#@b-Q29O4i2G1ipB012Gp!#^{/AQ!$meH!#@,+m!t_,!#@,Q!#rjd!s%%!#Xc2DQ4q!#Xc3!#nS=!#9='!#8n,!s20!#9U7!s+$6K!s[3!#9r/5Q3mO4!$Xk^!$^c87O6!#`WJ!s/%!$Nl$6O2!$Oy&|O2O3S6XO3S6YQ!$YLm!$qH%!t4%LO2S6Z!t#&S6[!#Z;h6ZO3Q4|Q6!$v]&S6\!#D`/!#p~a>!yz61Bf5!#;C%0Q6N!$hP'!#Ic$!&ek$X!y$$NQ6P!$65$6O!$6-6!$-MH>f0Q2kQ27Q!%uv'!#x1%1Q!%_13!s>%!%bZ$!}B+<f]faO9!}F-!#xP~!#xP-!}L8!$Y~%@O2S6]Q5C!}W'!sM26]!#cX8!}uD!$Yh$7O2f8!}G-4!}|H!sh/8!sh2!s2/!#Dy,8Q5I!~8I!#DqY!}L%!#z:M!|lE!|4/X!|4dCi2H4__x!#Tl$Hi2I4__x8!s4$!y+=5YQ!#Ep$!|W$5aO2!#Ew,29!$TH$!%k$%f3!&iK$^f8f9O!$r3%6P!&i`&5_!$8F$!#F3&5!#F3-6O2O2!&j2,7!xG$5!#F,;!$8yO!s+$H!s+$If0!}[21mO1O1!#ba1!%is3m!}h66fYf]p!#c&+=!}r-!#Fk=Q1pQ!#F<43!#F<-zQ3{Q2{Q1sQ2~O!&:j+!s4$S6^Q1!&5<A!%<k$!%<0+8!%<w$O3S6_!sc$vQ2~Q3lQ2}O3S6`!&0%1!#\s9f1O4!&0>5S6aO2S6bO2S6cO2g01\_g01^!s[$gQ2~fxg01_!#Z`+g!#@M'dg01`O!t2&!tS$BQ1[!t;$g01aXS6dQ18!#M7$e!#E9%eQ63!yD$nf1!#TMG!#5<=5D!$KW,!$K1,!#qn44p!#qn7f!#5?1!#qD$!#4T-m!#qi0g!s5/O!$wkw!$q,$!#m{I3cQ4;!#=B%59Q67O3S6h!#?Bh6hQ!$wr7!#?4WaQ!$r\7!v?;g!umM3fQ3eO!$1~&O7S6i!#pxe!{0$f!$TB$2Uf1Q5;!#TG$jQ1[Q6Nf1O2S6kQ1[Q56!#U=$l!$T|%6:f4!s\%4Q6!s\&m!#p_N!#TY/m!#[J%1nQ!|\%8!&v4%!#TX$!~@$c!#po/!#LhB2i2J2Hx!uk$J!s+$0!#O+G!#^f5lfTp+01a!$|'O6n!t=B!#^iU1n!vE'ofW!v1%!$vc`6oO8O5Q2{Q6^Q6cg01b!#7l&4iQ4KQ!%Bb&p!%hz$!tY-d!#YS$pO4Q3MQ4KO1S6qO3S6rp!#6P%p+01Xftg01c\Q!s=&p!#6X3dj!sB'O2Q6nQ6og0!#vU%eQ6pQ6q!s1+!%WfI!$-X>!|}@^!#~b1!|g?!v5$[f0f0O2!{J%!%[6%O1!wX-!#QdB!%Z0L!#jV>!#alD3o!uKH!#34$!~z'[Q3rQ3r!uV'!}z%f0!#?g&O2!u_MO7O9!#V?$gDS6s!ys6fQ3<O4Q6qO3f0O2g01hLQ2}!#^T-!%JJ3p,2HL!#<NB!#N62!#;T3!s+0!#Sj%4Q6g!#IT@!sO,5!#J10!#I3[!%4yW!$-m$1O2S6t!#<?Y6t!%_S+30O1!#Ts$u!#9`'g01ie!sr7O5!#<ibu!#<ir6t!sr3!w3:6i!#XU:6O6!$-CZ!s+$!#U?35YQ6jg01jIS6vO2Q6kQ6l!s<$mf7!#TxS>f0Q5!&0Q$[p,1Sf7!#<s$7!&2T%g01jfS6wO!#t7$!sQ'!$xi+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&08&!sH-d!sj2n!sH36!tx2!#L&+!sk,l!sI$6vO2!s$/Q!#lI%f7!#>i$6p!#lCQQ!#493!#K5%4!#4P2,1SQ6w!s>4!&5?/!sC5i!sC?!$Xn&2_!sC5!&3x-!s`5!&3Z&61!s`6!&2r-!#6N$!s$1f1O2eQ6sg01kj!%Y~>!sO$O:!#Aw-O8Q2{Q6_Q6bQ19Q1xQ6s!#OGIgO1O8Q6eO2O1g01m!wr$fp+01ip+01j!#O++f1frf1f0O2O6!#CD/6_e!tM$`Q6ag01nZ!sW$!wx%!%~G1flO6!#P=$g01oe!t:,!t50m!t5&5!uZ04!#Yy&zefj!s4'!s:'4!sr$[!s3$!&'tN33!#AG%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#YW$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%b[$hi2i3Ha!sy%ii2j3HS!%{}$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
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


(** * +0x2a8: last = (flush == Z_FINISH) && all (`+0x2a8 seqz a1,a1`, `+0x2ac and s0,a1,a0`), kept in s0 across the call
    (zlib 1.4: no spill here; it is spilled at SP + 200 after the LEN / NLEN bytes, +0x3c8);
    _tr_stored_block(s, 0, 0, last), ret +0x2c4 *)
Definition lastA (b : bool) : Z := if (flush =? 4) && b then 1 else 0.

Local Ltac b2e_run v10 v11 :=
  run_gen (DStA6a_2.PHA ++ [(10, ELit v10); (11, ELit v11)]) 12%nat (@nil bool)
    (@nil (option expr)) (@nil (nat * Z)) (@nil Z);
  blk_fin1.

Lemma b2eA : forall regs m (b : bool) len lft,
  HREGSA regs -> getr regs 10 = zw (if b then 1 else 0) -> getr regs 11 = zw (flush - 4) ->
  getr regs 18 = zw len -> getr regs 19 = zw lft ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x2a8)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_stored_block) : word) m s6a_rom)
    /\ HREGSA R /\ getr R 8 = zw (lastA b) /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0
    /\ getr R 13 = zw (lastA b) /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0x2c4)) : word)
    /\ getr R 18 = zw len /\ getr R 19 = zw lft
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DStA6a_3 ()) [] "#0t[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2g020mg000SS10g00<QS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1!s4%9O1S1:O1S1;O2S1<Q1;g002;S1=Q!sp&!sR&pB1000g01BiS1>g004=S1?Q1?g021YS1@p,1Sp,5flushp,2spf4O4g00G6S1A!s~$22mS1Bf5g023nS1CQ!u&$<3S1D!tp$!u=$EO1S1Fg024QS1Gg024mS1HQ15Q1FO2dO3O2g00M_S1IQ1>Q1?f3Q1D!uU$g00l7S1Ji201bn01120000!s'$O1O3Q!tU$Q1Bf6Q!tK$!s^$1!tF&KO1S1LQ1GQ!t<&L!t<&Q1Ig00JcS1M!uU'!s_$!vg$NO2!t%17!t%-2!t+$!sN$O!w5%P!t--P!t-,f4!sk18!tn1OO1S1QO1S1R!sf-R!sf3f4Q!wL79!wL$9CS1S!t0,:!t011!t{'!y;&TO1S1U!s2%VQ1GO3S1W!t9$p,1S!t{%!st=2Q!sg%X!sg%Y!sg&Z!sg$!v8'!s%M1!s%O!u7&[!{G'\!s/%!s$1S1]!s=7!sI1^O1S1_!u`A!yK$`O1S1a!u[&b!yG'K@S1cg025Pp,1Sg00n0S1d!ut'!tu&e!so'!s6&fO2S1gO2S1hQ1^O2O1S1i!tQ>!y0$j!tI&k!v~&cp,1S!w,1XO1S1l!uP'm!t#%n!t#>2Q!xm'o!t+&p!t+=1!s+-2Q!v-%q!vo5r!tE%s!tE>lO1S1t!t@&u!yF,]O1S1vO1S1w!u'AEO1S1xO1S1y!sl&z!zu&!{y%!|v1!sc+e!sS&{!tA&M!|I$!zi4x!uE/|O2S1}O1S1~O3O2!s$,g025mS20Q1<!s%$Sg026GS21g00:_S22p,3RNGg027OS23p,2fxf<!tY$:!tA41!w-:!}k+Q!w/3O1S24!s735!uW%26f;g028PS27O5Q!tK'0!tK41!tH-1!s57!tc+K!tN5!s$3S28!tM&9f;Q27O5O4!x3$!#4\50O4S2:!xQ00!xQ-8O1!sq&;O2S2<!|z$29cS2=f:!t:%>!y82!se+F!s`&?!#4w/S2@!sU9L!sU&A!y&&J!sT%B!tj<X!tj+C!sY1D!sY<U!sY+EO2S2FQ!u4=!#;%$!sT&GO2!wy=1Q!xn5H!s_&IO3S2J!t09P!sJ&KO2S2LQ1If9!#883!sS+R!sS&MO2S2NQ1If8!sS%6Q15O1S2O!s[$>g02;?S2Pf0g01PKS2QQ2OQ2GQ!s/&;!s/'?!s/'A!s/'C!s/'Eg017dS2RQ2OO1O3O3S2SO3!s$%S2T!}%$<FS2UO3S2V!t|,2f1O2S2WQ1Bf>f1O2O3!#@U$i211rpB1121!}p/!s$'i221RpB0122O2f0!sw,<Q!#;M>=Q!#;&$_!s>5bO2Q!#7p3=Q!#7Z$n!s>5pO2Q!#6$3=Q!#5j$w!s>5!#5<>=Q!#5-$!#4U1!si0>!u1:>!u1:>!u1:>!u1:>!u1:>!u1A>!u17Q!#6Y,Q21Q!#6O&!#4}'@Q26f?Q!#59129!s:&!#4'$!#3k-2<Q1IQ2=f>!|<%X!tt%!~x%!~P%!}{/2FQ!sI+!|Z-!|B%=!y,1!|&%<!s;$2OQ!z\+!zS%B!z_%Y!zV'!zQ=!zL7@!w{$S2Z!w~$S2[!vy0A!x%:A!x%:A!x%:A!x%:A!x%$S2\!x+<A!x+8!sj/B!tr:B!tr:B!tr:B!tr:B!yuAB!to5!ysDDQ26fC!ys6C!ysCB!ys%]!ysE]!ys;A!ys7@!ys:F!#5H-!ypQD!w^:E!w^:E!w^:E!w^:E!w^AE!w^6!se/F!tU:F!tU:F!tU:F!tUAF!tU3!y3DHQ26fG!y36G!y3CF!y3%^!y3E^!y3;E!y37D!y3:J!y3]H!wD:I!wD:I!wD:I!wDAI!wD4!sc/J!t;:J!t;:J!t;AJ!t;1!xWDLQ26fK!xW6K!xWCJ!xW%_!xWE_!xW;I!xW7H!xW:N!xW]L!w&:M!w&:M!w&AM!w&2!sa/N!sy:N!syAN!sy/!w{DPQ26fO!w{6O!w{CN!w{%`!w{E`!w{;M!w{7L!w{:R!w{]P!vh:Q!vhAQ!vh0!s_/R!s_AR!s_,!wGDTQ26fS!wG6S!wGCR!wG%a!wGEa!wG;Q!wG7P!wG:V!wG]T!vNAU!vN,g00lUp,3ROMp,3mem!#Rm$1pp,2zpp,2ds!#R{,rap,2spg006LS2bg007iS2cp,2HHO!w9$1Sg00JGS2dQ2b!sS$O2Q2d!#Wr%dQ!#\]%\O1S2eO2S2fO2S2gO2S2h!sf%Q2dQ1Jp,1SO2S2i!s5$!#[75!#W+-!#[/42jO2Q!t&%kO2S2l!tj+nMS2mQ1Jg00RVS2np,1pO1!ts$Q1cQ!s7'g00>GS2oQ1eg00GP!v$$O1O2S2p!t%&O2S2q!u&/g00W@S2r!sy3!s7&Q!s`0s!s`2XFS2t!s`3!s7&Q!tV'Hj!tV+!sq-u!sq2niS2v!sq3v!sq+g00>d!sn&Q1N!sq0w!sq2ZWS2x!sq'S2y!st'!s:&!wY4[!wJ/z!wJ+{O2S2|!t&1106S2}!y}$!tv/!s8'Q1cg00K]g00L=S2~Q1?g00i?g00E^S30!v#'1O2S31O1S32g00jZQ!sA0!uQ,33!tJ/1<S34!tJ-mQ1cQ!s8+g00T\!t?%gf!sw<5O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<!#4v$2hQ3<!#4HCYQ26fX!#4H5X!#4HBW!w6$3=!#4HC!sI+!#4H3V!#4H6U!#4H9[!#4HS!ux%1SQ2lQ3;!v%D]Q26f\!v%6\!v%C!z?$S3>!v%E>!v%;Z!v%7Y!v%:_!v%U!ux$1SQ2qQ3:!v%DaQ26f`!v%6`!v%C_!v%%?!v%E?!v%;^!v%7]!v%:c!v%U!ux$1SQ2sQ39!v%DeQ26fd!v%6d!v%Cc!v%%@!v%E@!v%;b!v%7a!v%:g!v%U!ux$1SQ2uQ38!v%DiQ26fh!v%6h!v%Cg!v%%A!v%EA!v%;f!v%7e!v%:k!v%U!ux$1SQ2wQ37!v%DmQ26fl!v%6l!v%Ck!v%%B!v%EB!v%;j!v%7i!v%:o!v%U!ux$1SQ2|Q36!v%DqQ26fp!v%6p!v%Co!v%%C!v%EC!v%;n!v%7m!v%:s!v%U!ux$1SQ33Q35!v%DuQ26ft!v%6t!v%Cs!v%%D!v%ED!v%;r!v%7q!v%:w!v%T!ux$g02<f!#I/RQ2bQ!#H}/2dQ1JQ2c!#B^$2cQ2bO!#y5$>:!t']A!t''g02?P!#zi'!t&%!#J+51Q1`!w<%EO2S3F!tQ&@c!tQT1!$'_:!#tH$8O1!s$5S3GQ1|!v33!#MP'2S3H!u&$!s6%!t1$4O1S3IO2S3JO2g0146Q!#EZ$K!vp&32O2S3Lg014[S3MQ1eQ2eO2S3NQ2mQ1JQ1!s4$O!wG'e!#E[%JQ2fO2!xz%S3P!s/'Q!sN&!s\%Rg015CS3Sg015_S3T!t,%f1O3pB0000i232Ha!yH$3S3UQ3RQ3!xZ+!t-+!z&$3S3VQ!to%1fO2S3WQ!td+1f!td+1g!td,X!s/'Y!t#&!tO%1f!tO,!tI'Z!tI01gO2S3[!tL1\!tL&!xi%]!tL,3E!tL+3F!tL,^!s/'_!tL03E!tL5`!tL0!sk,!tI'ag02B;!#Pi$!ti$bQ2iQ3[!t}'h!sW-!tA$cf2g016CS3dg016]g017C!w^'O2Q3OeS3eO1S3fQ3^f5Q!s3%gQ3Xf8!s3&hQ3PQ1?Q2Rg018DS3iO1g004[S3jQ!s3%19NS3kQ1?f1O2S3lg01:JS3mQ1?!sE$:hS3ng01;LS3o!s;'<7S3pg01<VS3qQ3qg01=6S3rg01OCS3sQ!sQ&Q3pQ!sG$Q!sB$=VS3t!sB:>:S3uQ1?g01?kS3vQ1?Q1JO2S3wg01@NS3xg01?HS3y!sA$3O2S3zO4g01A5S3{O7S3|Q!t,9Q!t$$Q3zQ3xQ!t%%!|_%}O4Q!sa%~O7g00f6S40Q3q!u[$UBS41!su9!t4Ag01T[S42Q3w!t-'43Q!srYQ42!u$&!$%G%O2!sz+4!szeeO2S45!sx+6!sxef!to-7!sueN!su-8!s^H!xB+49O7!s$+8g01AU!sd,rO2S4:g01B7f0f2Q3dQ1>g01CIS4;O2S4<Q1!$'U$1Cif0f2O2Q4;O!}B$DU!z[%f1O3O4S4=i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!sr$!#3>%f0O2S4>Q2df0!za%4?O2g01UfS4@!t`$?f1Q1JO3Q!s6/!y1&!s;1e!s62f!s62NO3!s3+3I!#zQ-!#4h,7f0!#:'&f<O2i287__arith!uB$8i297__sat34!s7$9i2:!s7&2!s7$:i2;!s7&0!s7$;i2<!s7%28!s7$<i2=!s7&9!s7$=!sN'>!s_&1!s7$>!sv'?!s=&3!s7$?!tF'@4cstr!s4$@!u_+!#<8+JO3S4A!s?6!v['S4B!sD6eO3S4C!s?6fO3S4D!s?6NO3S4E!s<23IO3S4FO2S4GO2S4HO2S4!xO$JO2Q1>!#C+%1Bf|Q!$6o%!$H|%0!$4y+J!$Hr5!#ErB~Q26f}!#Er5!s:%O4S4K!#Eu8!tM$g02BlS4Lg02CJS4!$IH,NO2S4N!|#$!to000!to-S4O!#FYC!sI+!#FY3{!#FY6z!#FY8p+01A!#F\:S4P!#F_8i2A3P1!sR%Afy!wL,{!wL$S4QQ!$B0%!$EG$4R!|S%4AQ4J!wB0!vd@Q4LQ4NQ4;!vKBSO3S4T!vNC!sL$UQ!uJ;f1Q4Ag01YkS4V!#4X$Q1?!y?C!v^$Q26p+01@!yE5!s=,O4S4W!t_$@p,1Sf1!$?n+4X!ut=M!#3y$2S4Y!u~EZO3S4[!u~C!sL$\Q!yQ8}!yQ7|!yQ=C!yQ=]!yQ;B!#J0%B012Bg01ZIS4^!~i0?!yg+!v^&!$AR&Mf0!#:z$1S4_O3!si%fw!#8Q$6S4`!zH,~!s\-!x9$!$SI%S4ag02CgS4bg02DHS4cg02EPS4dQ22f~g02FVS4e!tH$g02GZ!xt$Q!to$1S!s0%Q1}!s9'!u&&!s=%!#k:'2RQ1?O1!$>{'4fg02H7S4gO3S4hg02I>S4ig02JAS4jO4S4kO3O2g02KES4l!tY$Q4kQ2RQ4cO1O4S4meS4nQ4mg02LLS4oQ4cQ!u'$!vC%!u%%AQ4hQ4iQ!sz%pO3!sh'f0O4Q!t#$!sU&p!t&/qeS4rQ4qg012AS4s!wG0BQ1WO2S4t!$FM-4u!y=,!sM+ZO2S4v!$8u$4w!sG6bO2S4xQ1iO3S4y!sG6kO2S4zQ1nO3S4{!sG6pO2S4|Q1sO3S4}!sG6uO2S4~Q1wO3S50!sG6zO2S51!#vw1S52!sQ6{O2S53Q1~O3S54!sG52?O2S55Q4RO3S56!sG6AO2S57!$J]$MZS58!$ZG$59!tC%:Q3SO2S5;O2S5<O2S5=O2S5>O2S5!t&$@O2S5!sk$BO2ftQ4sQ4wQ5Bfp!s1$yQ5Afl!s1${Q5@fh!s1$}Q5?fdQ4sQ50Q5>f`!s1$2Q5=f\!s1$4Q5<f[!s1$6Q5;f5!s1$:Q3Sf2Q1GO4S5CO4!s$3!uU,!xy$g02N8S5D!z8&B!z8/5Eg02O<S5Fg00S^S5GQ!s%~Gg00T=S5HO1O1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5h!#43%5i!vk-vQ1IQ5DQ!vS$PDS5jQ1!t%$k!sT'l!sT-x!sT/QLS5mg02RTQ5h!#Uc$5kO2S5n!sa'o!sa-z!sa+Q5mQ5hQ5jQ1mO1O2S5p!sW'q!sW-|!sW7r!sW%r!sW's!sW-~!sW-jQ1vO1S5t!sO'!#38,!}6$!sO'F!x6'!vA$!sZ$wO1S5x!s_'!#3/,53!s_1!sT$z!sO'!#37,55!tY1!#?r'5|!$dz&!sQ+7!sQ059O1S5}!sL&!}V%~!#:k0O2O2S60eQ60eg02S\S61Q5E!~R&Qg01KaS62!#D7$TdS63O2S64g01MTS65Q1?Q63Q1VQ5hO4S66Q2QQ64Q!s@,YQ5kO4S67!s@4aQ5nO4S68!s@4jQ5pO4S69!s@4oQ5rO4S6:!s@4tQ5tO4S6;!s@4yQ5xO4S6<!s@4eQ5zO4S6=!s@4FQ5|O4S6>!s@4LQ5}O4Q2RQ64O1S6?O3S6@!#;e&!s$,S6AO3S6BeQ6BQ4!yp$2iQ2m!$,27!s%~!s%g9!#cO6!s$~1O1S6CO1S6DO2S6EO2S6F!{L$!#`k'}O2S6GQ2mQ1}Q!sM%HO2S6I!sM&3H!w2$!#OI,TO1S6JO2S6KO2S6L!sv'yQ2m!#@}+!sq%MO2S6N!|@%6OO2S6PO2S6QQ4sQ2iQ6EQ3KQ3LQ3NQ3QQ3UQ3VQ3WQ3YQ3ZQ3\Q3]Q3_Q3`Q3aQ3bQ3cQ3fQ3^Q3gQ3XQ3hQ3Pp-0Q1?Q2RQ3iO1Q!#_u%Q3lQ!#_a%Q3n!#X:8!#_C7Q3|g01OgS6R!sE7f3O6S6SO7S6TQ!#]x%Q3|O8Q4:Q4!#Sv$!#Tn$5!#WI$!#WA$i2C4__p!#WO$CS6U!u+&1SQ4>f!$/n&Jf1O2S6V!#V4-!s+$CS6Wf0Q2kp,1Sf`O!#T^$!#UK$!#U@$:!#U@$!#U]$!#UR-!#UG-!#U<-!#U4%!wE~!wEY6S!#]2?g01E4S6XQ!#bd%v!tK$jO2O3Q3xg01T8Q1?Q45Q10Q1\O1O3S6Y!#]_%O7!wy,!#bWCIWS6Z!t/&!{3%[!#^N&6\!x^C!xV']!xV+f1!xQ$cf0Q!$:D'O2Q2mf!|:'^!xe7_f0Q2i!xesO4Q4sQ6IQ6P!s/$GQ6H!}@~!}@[!wj@!#hK$GO2Q3xQ3z!wb&Q6S!xTLw!yH%>e!yc01|O2O3S6`!yK'!xYJa!~1,2dQ3Gf0O2!~8,Q1Mf1!t&$S6b!#aN0!xY'!y1$g!#UZ$d!~A~!~A~!~Ah!#mt%!}lT6`Q6ZQ!}\+!w~Kd!}Y1f0!}Q,Q6b!}R$!wt7ef0!xV%!$Fl%S6f!x%t!}]&LQ6OQ4sQ3HQ6K!x=eQ6UQ6Wf0Q3!#{t'fD!z-~!z-~!z-M~!#8JLQ!#8E+J!#pB'!ydKg!yd/4?!#80'J!y\9hf0Q3H!wMw!yR&NQ3SQ4sQ2yQ6M!yRn2{!#Cq'fL!#4[~!#4[~!#4[f!#?q2z!#?q%!#4n7!#>wLi!#>w7z!#>w+!#>m8jf0Q2y!waxO4Q1G!#[>/!$Mn'2UlS6k!#[;%C!#[;-6lQ5gO2S6m!#6O%mQ6DO!$_i&!#KK&6kQ6lQ5vO2S6n!sO&n!sO>wO2S6o!sO&o!}]%!sO8GQ5wO1S6pO2S6q!sW&q!t$'3S!#Tg+reQ6reg02W0S6sQ6lQ2QQ62g01HVS6tQ1?O2S6uQ65Q!s4$Q5gQ6DO4S6v!sP$!s@/v!s@&w!s@4wQ6JO4S6x!s@36p!sZ&yQ2RQ6uO1S6z!#R`+{O2S6|eS6}Q6|Q1GQ3SeQ3SeS6~g02X9S70!wD&D!wD/71Q6zO2S72eS73Q72Q1Gg02YBS74!#ft%!#`9&E!s^05!tT$2g02ZKS76Q1>O2O1S77O4S78eS79Q78Q4bQ62!s%$3!v>%7:Q6tO2S7;Q7;Q62Q!s7$p-0f0!sM+p-0f1g02[QS7<!#pG%65Q1;!v$$IQ1cQ!#av'K!tc0=f1O2f0O2O1f2O4O2i2D1yi2E1si2F1kn200112D00012112E12Fi2G1ai2H1n!sD&G!sD'D12H!|{$GO2g02\VS7>!t]&!tK%F!tK0?Q2RQ7;O1S7@O3S7AeS7BQ7AQ3dQ3j!s@&CQ7@O2S7DQ1AQ7Cg02]\S7EQ22g02^cS7FQ5SQ4;Q2RQ1>!#m&%=Q6!#\t$7Gg02`5S7HQ25Q6AQ6{Q2~Q1?Q4fO2S7IQ77O5S7JO7S7KQ!tV%LdQ7Lg02aAS7Mp,2fxQ22Q!t7%!t4'7G!st&77p+01HQ4fQ4g!uR%Q25!#tY%GQ27g02bLS7NQ5jQ28O1S7O!zh$3Q5FQ5HO1!s4'jQ2HO1S7P!s7'z!sN-JO1S7Q!s7-KO1S7R!s7-LO1S7S!s7-MO1S7T!s7-NO1S7U!t=,1J!tK,p!s/'h!sF9!s4?FQ5U!s40V!s40W!s40X!s40Y!s40Z!s4,x!s=-\!sK0]!s4,n!s/'t!s/'k!s/'r!s/'h!sa-c!so0d!s40e!s40fO!y_$!y\$3!s$ES7V!sEAWQ2Rg02cUS7XO1Q5GQ6pO1S7Y!tB$uQ!#5H+!#57'!#4~'y!s/'!#5I'H!#`2%6C!{K%ZO4!sJ4G!yr%!sB8I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=%!#=?+!s$cS7[Q2RQ76!~0&2Q76Q76!#<j$\!sA3;Q63!sA%]O9S7^Q!#}S%!#:d%3d!#=X$d[S7_Q3j!#}o$2S7`Q65Q!s9,Q!s`,O4S7aO2S7bQ1AQ7`g02edS7c!#9I+!#:Z,7GQ7J!s`+8Q7aO3dQ4<g02feS7dQ16f0O1Q16f1O1Q!#pi%6f2O1f1f0!$;9&g01aXS7ef3f2O2Q!s/$1O2O3S7f!#F`$!sN%Q7e!%AK$!s/%0O2!sh&6f3O1!sA$!$,J%S7gQ7f!sB&4O1!t$$!sB&g02gCf2!tO%f0n20!$/X&!$7t$000i2I2b!$,r$Ii2J2b!#f3$J!s+$HS7hQ!uR47gpB112I!s+$J!s+$HS7if0Q1:Q26Q1IQ25O1S7jQ3dQ1?Q25O2!uM+!sK%!uO$Q1:Q7jO2O3dO4i2K1HpB212KS7kf6f5f4f3f2Q4VQ7CQ7@!s+$!#@C0I!#@C/lf0O3i2L1l!u3$LS7mf1Q7Kf0O6ON!$46-g02ggS7nQ7lg02hlS7oQ7^O1S7pf0O3S7qQ1SQ!%G@&Q!%G;$2j0S7rg02k8S7sQ6Ag02l@S7tO2Q7p!#Y:$UO3S7u!#vT%!$2B'K!xQ'v!$2E-!tV%mCS7w!#Et%HQ7lQ7^O4!$5~:I!#@K%HQ27O5S7x!$6%,!#wg$!uG$nGS7y!uG&zO2O1g02oIS7{Q7l!se$g030PS7|!sJ&}O3!$6`%O2S7~O!$3s,!$7d/7n!w>&J!w>/80Q!vU&81!vU&!uy5L!uy&82!uy2Q!ut+IQ80!ut@J!ut&I!$8t2!uq%80Q!ud%Q7{Q80!sP%!uR183!uR,!$:6FK!t@&J!w6%84!$:93J!$_O,!$:6$Q1J!$:7+85!~h'!$:7'!%Py$86Q!$9[@!sQ-!$dJ$!$9`2!x7$O!$9c4p+01GO!$9f;M!wO'8!$9i4!s$1!xq'S89f0!xp3L!xp0:!xp+;!xp<!%55%S8<!xp<KQ8:!xp@L!wV&K!xp::!xp/:!sP%!xp2=O!#SC%!uA+M!uA0>Q7pf!w=$?!uA31B!#7S$S8@!uJ&O!s5%AO3S8B!uM<LQ8>!uM$S8C!uP;M!uP&L!z$&D!uS+!$+V&8>!uS&S8E!uV$>!sV%7}O3S8F!uY-GO!{CHO!tA&N!tA&H!{C4N!$BV&8IQ1SQ!{3%!zx;!ze>L!ze:K!ze=Q!vx%JO3S8K!zh?S8L!zk1Mf0!xJ,O!xJ0NQ7pf3O3S8O!xJ66!tA%P!tP&R!s5%QO3S8R!xJ<O!t7&P!t70S!x]&T!wB;P!wB&!%:n$S8U!wB+4!x]'S!x]+V!x]$S!sV%!x]%W!x]-X!%&]%!uD17!u5%Y!uD&S!s5%ZO3S8[!uD<P!uD&Q!uD0\!uD&]!uD;Q!uD&P!uD&^!uD+!$3I&8\!uD+_!uD$\!sV%!uD%`!uD-a!zyGS!t?&R!t?&b!zy4R!zy+c!zy`P!zy:O!zy=U!w1%d!$IK78e!zy/f!zy1gf0!x539!ss%hQ8dO3S8i!x%<S!x%&T!x%0j!x%&k!vh;T!vh&!%=n$S8l!vh+8!x%'j!x%+m!x%$j!sV%!x%%n!x%+!t\0T!t\&U!t\0o!t\&p!t\;U!t\&T!t\&q!t\+9!t\'o!t\+r!t\$o!sV%!t\%s!#<|&!yZFW!t:&V!t:&t!yZ4V!yZ+u!yZ`T!yZ:S!yZ=Y!xe%v!yZ9w!yZ/xO!$v60!wJ+V!wJ&W!wJ0y!wJ&z!v6;X!v6&!#3i$S8{!v6+<!wJ&!s}%X!s}0|!w]+}!w]$|!si%!w]%~!w]+!tA9Y!tA&!%7i$S90!tA+=Q1I!#`%$91!sH,O4S92f0i2M1x!up$M!t$0!sf3!u%+Y!u%/93Q7O!#>k&93!t+&RQ7X!w]%!u$@Z!u$&Y!u$&!#DG+>Q!tx%!s@%O4!x-%ef0O1Q92Q7hQ!#M@'9Q91!#M8&8!#M829!#M8'91!#M8%!#M3%95!~}'C!sP$8!&#Q&:!sm$dO3Q91O3S96Q4VQ1;Q91!yr$!u@9\!u@&[!u@&7!u@+@f0!s?,O4!w/$0f1Q29f0O6!sv;[!sv&Z!sv&8!sv+?!|e&!s@%O4g031SS99!}`D]!sy&!%:u$S9:!}`4!%;7&S9;!}``Z!}`:Y!}`=!%:yES9<!}Z,S9=f@Q4s!zp1!w<-!uI&!w='Q!#Jw4@O4S9>!tu,1Bf@Q2;O2S9?!#JV,9@!sI3?O2S9A!$W&-9B!sJ3AO2S9C!sm/D!sI3CO2S9E!sI/F!sI3EO2S9G!sI/H!sI3GO2S9IQ2IO3S9J!sD3KO2S9K!wE/S9L!sK3MO2S9M!sK&!}m$S9N!wm1!#A6&^!wm5S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9WO2f0Q4sQ9>Q9WQ!$Z{,f@!$Zx$9X!vt0Y!yx$!%lT0@!$ZZ$9Z!$ZZ$9!sD4kO2S9\!$ZW$9]!sD3pO2S9^!$ZT$9_!sD3uO2S9`!$ZQ$9a!sD3zO2S9b!wT/c!sF0{O2S9d!$ZC$9eO2S9fO2S9gO2S9hO2S9iO2S9jO2!#3W%!vq%\!%va%;!sr%f0!uy-!#33$S9kp+01OQ9Xf8Q1W!$uC$Q2PQ1WQ2T!|+'lO6!{w$[Q9j!t03Z!t02_!t&,mp!#Op$Zf8Q1Z!t&-Z!t&-n!t&%9[Q9i!t&3b!t&2i!t&,op+01GQ9!t&$b!t&-b!t&-p!t&&]Q9h!t&3k!t&2n!t&,qp+01CQ9\f8Q1k!t&-k!t&-r!t&&_Q9g!t&3p!t&2s!t&,sf~Q9^f8Q1p!t#-p!t#-t!t#&aQ9f!t#3u!t#2w!t#,ufzQ9`f8Q1u!t#-u!t#-v!t#&cQ9eg031mS9wQ1;Q!z7%!#<r'\!#<r/xg032KS9yQ7W!zf&!#To$!$b:-f<Q1zO1S9{!tI$;!sC0O2S9|O6!{6&!t;$!$bt/9}!u\'!s>-!zs1!{|&!ua'~g033OS:!$,g$;!sG$!sb+Q1J!#=I%1;!#3S$Q1IO2S:1!$1B~!$1BA43!$7S+!sH9!$N<,43O8!$0eH!$0b&A!$x\%J!#;b$6V!$vz$!s=$2!s=$!#6U'!$0p1!$;|0Zf^!#@S%!$0nf8Q2\f0O6i2N1A!s:$N!{63{!{62~!xS+:2fuQ9df8Q1{!{6-{!{6,:3O6!$f;19>e!{H$@Q9VQ!{C&?!{C&9xQ!{'%2;O2S:4!{'&!yq$f<Q2;O1S:5!z~+!z1%2S:6O6Q9@!za+!#}S$9~Q:6Q1BfA!su&7f0O6S:8!u]'sQ9BQ9U!tS'A!tS4?O2S:9!|X+1S!tT%?O1S::!|T-1S!tU%;O6Q9B!|8-1SO1Q9kQ:;!tV&?O2!tS%<!tS-DQ9T!tS'C!tS4AO2S:=!v$3AO1S:>Q!up%D!up>A!t@'?!t@-FQ9S!t@'E!t@4CO2S:@!t@3CO1S:A!t@&F!t@>C!t@'B!t@-HQ9R!t@'G!t@4EO2S:C!t@3EO1S:D!t@&H!t@>!se$E!tC%F!tC-JQ9Q!tC'I!tC4GO2S:G!tC'2HO1S:Hf<Q2GO1S:I!xN&:HO2S:J!#5r+IQ:HO3S:K!t_&:HQ!|+-2I!|+'!#Kk-:HQ2I!#Kk&H!#Kk1:H!#Kk'2I!#Kk/!uU&G!vo'L!uR-LQ9P!}`22K!#?/3!#H\&!ta%p+01TQ9Kf8Q2K!}g,2K!}g-M!#9w%NQ9O!t-3M!t-7Y!t-1SQ9Mf8Q2M!t--M!t--NO6!#E2$f:f1g033lS:Of1Q2TQ2TQ4<f0O5O2i2O2Hr!s|$O!s+$1S:P!$rf2!#3W%!#WL$9=O2ei2P3Hms!vE$P!vb%i2Q4__rc!s4$Q!sr$Pi2R4Hinv!s4$Rf1f0O2n211100001012!s/$0!%Cc$KS:Qi2S3Hf!t^%S!sVCi2T2H!&;U$T!sRC!s+$2!sL'0!sL-12M000i2U1e!u1$Ui2V5Hacc!uT%Vi2W4Hac!uN%Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!sk%[i2\4Hsc!%7@$\i2]3Hs!sx%]!%/D0WQ!#Ow'!{m%!%+N3!%$j&S:R!%+OC:S!%2tC!sI$!%'B:ei2^3P1!%8f$^!#;`'0O6i2_1E!sM$_f0O1Q4JQ4@Q4BQ4I!uG6!%1e$!%1$:4U!tO<f0!sz$!%0m$!u^'!%0rGC!#T4%BQ2!%0r6B!#T1&:!tc$!%0`$!%/q:!%/c9p+01@!#T15f~!#T-<E!#T-:S:U!uy9!s-$BQ!%/X957Q!%/?,y!vC'!#4u$!tL'!tI%A!%/G/!vk'!%/L&:WQ4b!%,8/AQ5EO3O2!%+s+AQ5E!$,d,:XeS:YQ:XQ!%,r1BQ6l!%,_:BQ6l!sj/ZeS:[Q:ZQ!%,Z1D!#Q`$:\!#Q`-:!#Pv/!sM&ZO2S:^!%,Z$:_!sG6bO2S:`!#Q~$:a!sG6kO2S:b!#R%$:c!sG6pO2S:d!#R+$:e!sG6uO2S:f!#R/$:g!sG6zO2S:h!#Id2:i!sQ6{O2S:j!#R=$:k!sG5!#Ad$l!%,Z$:m!sG6AO2S:nQ1IQ58Q1!&Zd':o!tC%p!$qh$:qO2S:rO2S:sO2S:tO2S:!u?$vO2S:wO2S:xO2fvQ4sQ:_Q:xfr!s1$aQ:wfn!s1$cQ:vfj!s1$eQ:uff!s1$gQ:tfb!s1$iQ:sf^!s1$kQ:rf]!s1$mQ:qf7!s1$p!%,Z,:y!#9l5!uU+!xy$Q5DQ71Q!%&6':z!sG-^!sG-!%&%&:!$~a,:`!sG-!%%g&:|!sG-b!sG-!%%W&:!%3;,:d!sG-!%%G&:~!sG-f!sG-!%%?&;!%3\,!xs$!sG'!%%#&;1!sG-j!sG-!%$w&;!%3s,:l!sG-!%$j3!xf&!sD%jQ:oO1S;3O!%$j,;4!#3o0O2O2S;5eQ;5eQ61Q71!y]&!$}i$!%$:'!%$%'!%#p'!%#_'!%#N'!%#='!%#+'!$~s'!$~b6;3O4Q6?O3S;6!$;w5;7O3S;8eQ;8Q4sQ6FQ!$yRo!$^,+!$vx$bO!$^$~!$^$QQ6]Q!$r~-!tkn!$r~xQ6aQ!$oL/f!vm~!vmVdQ6ef0Q!$l7&fO!$l7~!$l7yF!vq~!vqVgQ!$iY2FO!$iY~!$iYzN!vu~!vuViQ!$fh3NO!$fh~!$fh$Q6kQ75!$fP$;9!$d}$;9!$f#975!$fP$;:!sO&:!sO>wO2S;;!sO&;!$fP975Q6pO2S;<!sO&<!$fH5;=eQ;=eQ6s!sV${O2S;>eS;?Q;>Q6~Q70Q7?!$dE$;@eS;AQ;@Q1GQ!$d@'F!#fV%G!#fV-;BQ77O4S;CeS;DQ;CQ4bQ!$cmCQ!$ch=8>f!$cU1!$cF6!$c<>!$Ir2H!u#0E!$aW$;FeS;GQ;FQ!$bt&Q7E!$O6;HQ25Q;7Q6{Q!$bM&;HO7S;I!st&JdQ;JQ!$bH>!sd&7p!$G<$!$bH6IQ27Q!$Qf3!$Q'&Q!$P~<;H!$P~5Q!$M2D7=f0!#Lp%LS;Kf1Q;I!$Lr4Q7nQ7=!$C?&;L!z:$!$L`-Q7rQ7sQ;7Q!$LQ3;MQ!$Dn0Q!$2[-J!s~$!$CM2!$Gc/!#Bp%=!$C6,7=!sb&!$C6/;NO!$KT:!$EB';MQ!$E'1!$Cl$!s\%!#Rz;!$BB,!#Rc&L!#}K5!#O~$!$II+;OQ!$$'XJO!$$'8I!#R{68AO3S;P!$#}>!v7/S;Q!$Hr4N!|00R!xY+S!vV,!t>+!#MA$P!$Hr%;T!xK<MQ;R!$Hr?N!{]&M!#Vf2!xb%;R!xb-;R!sP%!xb2UO!$Hr+!$C;$1O3S;V!u-38@Q8JO3S;W!t}<N!sg$^O4S;X!xl1!$Fm+!$H0'N!$4s&;YQ7{Q8N!sh%7}O3S;Z!to-[!$H0=!$A4,!ym'P!#YR&;\Q1SQ!yX\N!yX:M!yX8ZO3S;]!$-W?;^!y[1_!$Gb$8\!$GO&;`!w:4!$GF&Tf1O2S;aO3S;b!wF<Q!zJ&R!zJ0c!wY&d!y[;R!y[&Q!$2Q$;e!vr+!$GF&;c!ws+f!ya$c!sV%!ws%g!ws-hO2!u;4Y!$B-$;!$B-<R!u/&S!u/0!$B-%;!$B-0!$EV,!$Fo&;!$Al';l!tm$j!s{%!tm%m!tm-n!y`=q!y`4T!y`+o!y``R!y`:QO!#`7;W!x^%pO!$5B@;q!yi1r!$FR$!wA,hQ;pO3S;s!wA<U!wA&V!wA0t!wA&u!yJ;V!yJ&U!yJ&v!v\+!$FI&;t!w[+w!w[$t!sV%!w[%x!w[+!v[$!$AW0!$DM,!$Ea'y!st+yQ7{Q8y!tT%!st%z!#9A&!xL;!$@4,!xL'!$@l';{!xL`V!xL:U!xL=[!xL%|!xLC}O!$ED9XQ93!wh&~!u^1!#>6+!$Do0Z!xM/<!$`K&S<1Q7{Q<0p+01Y!vk%<2!vk+!t#/!$?A+=!$BS%!#7J&S<3f!#oN$M!sY=!tZ/[!tZ04!$DH,<4!t#&!$DH>!$=V,!$D-&!$Am+1!$D-'<3Q95Q!$BvH^!{4&]!{4%<!#<8+!$Bv%]!t/+!$Bv<!$Aa,?!$Aa1Q!$BWE_!tR&^!tR&6!zp4^!w7+7!zp`\!zp:[!zp=a!#mO;<8!zp-<9!zp,S<:!$BZ4!vx/!uL&!vy'Q!#D59@O4S<;Q1SQ!$BB$!$A|$!$A_$!$AB$!$@}$!$@e-!$@['!uI$S<<!sA-M!#{w-S<=!$@Q8`!$@Q5<>O2S<?O2S<@O2S<AO2S<BO2S<CO2S<DO2S<EO2S<F!$@Q&<;Q<FQ4sQ!$@3-!$?s$!$?[$!$?C$!$?'-9b!#jy$<GQ9eO2S<HO2S<IO2S<JO2S<KO2S<L!$>\1^!$>\$!$>@$QQ9XQ!$=~,<L!sR3ZO2Q!$=h$MQ2ZQ!$=N,<K!sR3bO2Q!$=8$IQ9ZQ!$<v,<J!sR3kO2Q!$<`$EQ9\Q!$<F,<I!sR3pO2Q9sp+01AQ9^Q!$;q,<H!sR3uO2Q9uf|Q9`Q!$;A&!v>$Q!$;<7^!#3f/MQ!$;+5Q9{Q9|O6Q!$:PC4R!$%,&S<NQ!$:F:!#t~%!$:7m!%}\$3ig01PkS<Og01QWS<PQ1?g0357S<Q!s1&`Q1?Q58!#pv$2S<Rg01R@S<S!s>$IO2O3Q!s3&!yb$TO3g01RiS<UO2!$;G&O3S<VQ!&Cv,0!$|-$9lQ1?O1f1Q!&D,$2O2O4S<W!$;lC4!$;lB!%YOWwQ3xQ!&Cb%!#s`%!&>8'<XQ!%dF94O6S<YO7S<Z!$=0+4!$=0Di2`4__x!#5#$`!s+$!$=>'!$=A,!&<F'1!&=7&2O2f3O2S<[!sL&!$%^'O!$=U:`!s+$C!#l~'!$=_,|O5!#_ek!$=_&!s5$N!|w3{O2Q:2fwQ9dQ!$=&5<;!$=&&<E!$=&2<MQ!$<w0Q:5!$7:%@Q!$<;1<D!$<;2<MQ!$<01Q::Q!$;p&!$;M1<C!$;M2<MQ!$;B0Q!$;;,!$:q1<B!$:q2<MQ!$:f0Q!$:_,!$:=1<A!$:=2<MQ!$:20Q!$:',!$9^1<@!$9^2<MQ!$9S%:HQ:IQ:JO6Q:KQ!$7k-<<Q<?!wq2!$7k8\O!$6c/VQ9KQ!$7Q&<=Q<>!sl3!$7Q7[!sl1UQ9MQ:NO6Q!$6ZA<:O2!$44$!$6S%!s+$!$6K%!s+$!$6CD<\!s/$S!$5hG!$66c!to$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!$5J0!$18$!#Bj$!#?&%!$5J4!$-m,S<]!$5OC<!':ND!sI$!$1':!wK%!$5H/!sA$!$5C%IQ4@Q4CQ4H!u@6!$5CC!tC;f0!sz$!$5C$e!$5>IE!#Fs%DQ2!$5>6D!#Fp'_Q!$5>^B!#Fp9A!#Fp<G!#Fp<`!uw9!s-$!$5A;:n!$5A-{Q1ef0O6S<a!sF&!tD%C!$5</e!$57+<b!$572CQ71!$570CQ71!$4K,<ceS<dQ<c!$572DQ75!$57:DQ!%Sg$!sj'eeS<fQ<eQ!$571F!$57$<gQ!$57,<h!w&,!sM+ZO2S<i!$57$<j!sG6bO2S<k!$57$<l!sG6kO2S<m!$57$<n!sG6pO2S<o!$57$<p!sG6uO2S<q!$57$<r!sG6zO2S<sQ!$571<t!sQ6{O2S<u!$57$<v!sG52?O2S<w!#I<%x!sG6AO2S<yQ1!$57$!'i,'<z!tC%{!$/O$<|O2S<}O2S<~O2S=0O2S=1O2S=2O2S=3O2S=4O2fxQ4sQ<jQ=4!&;v$<lQ=3!&;v$<nQ=2!&;v$<pQ=1!&;v$<rQ=0!&;v$<tQ<~!&;v$<vQ<}f_!s1$xQ<|f9!s1${!$57,=5!#8I5!uU+!xy$Q5DQ7?!$57+=!&>c,<i!sG-!$57&=7!sG-k!sG-!$57&=8!sG-m!sG-!$57&=9!sG-o!sG-!$57&=!&N+,<q!sG-!$57&=;!sG-s!sG-!$57&=!#PN,<u!sG-!$57&==!sG-w!sG-!$573!xf&!sD%jQ<zO1S=>O!$57,=?!#3e0O!x]$@eQ=@!$57$?!y]&!$57~!$57$=>!$57&=A!$575=BO3S=CeQ=CQ!$57~!$57%!%yn~!%ynS!$572!%vXt!$57~2spfhO!$57~!$57bhO!$57~!$57yHO!$57~!$57eHO!$57~!$57zPO!$57~!$57fPO!$57~!$57+;B!$57$=D!$3l$=D!$4f9;B!$57$=!&zP%=E!sO>wO2S=F!sO&F!$579;B!$57$=G!sO&G!$575=HeQ=HeQ6s!sV${O2S=IeS=JQ=I!$57%;E!$57$=KeS=LQ=K!$57/!%S[$7O4S=MeS=NQ=M!$4|dN!$4|l80!$3s$=OeS=PQ=O!$4iL=B!$4i-=QO7S=R!st&SdQ=S!$4i?!sd&7p!%O5$!$4i6K!$4iZ=Q!$4iX8>!$4i,=Tf1Q=R!$4i8!%Ng$0O3S=U!yl$!$4i5=B!$4i4=VQ!$0e0Q1SQ!%NV1!$2x/8EQ!%Mt-=WO!$4?:!$0g'=VQ!$0P1!$/9$!s\%!$4s0!&JW$!#nc%e!$3m+=XQ!%LH1=Y!$2A-8S!uv+Z!tE,!#D@$2WQ8QO3S=!%I`3!%KX1!%K>,0Q8VQ!%Jv-=\O!$1<,\!$1<&=]!t<38@!$-&$=^!t<4!%JP0!$0$,1Q8_Q!%In-=_!$8+2cQ1SQ=XQ!%GK1=`!$-b$;j!$-b&=a!t`4!$-b&Vf1O2S=bO3S=c!tl4!$+31!%Fy+4Q8mQ!%FY,S=d!$,Z'!t3,Y!$%?$=e!t#4!%F^0!$+5,5Q8rQ!%E|'O2S=f!uk1u!uk'!%C\/S=!%J8%!tK,hQ8vO3S=h!$&d;WQ8|!#}g$=i!t^1!%CX+8Q8}Q!%B}'!uZ%!#~=2!$$u+!$%o&93!#~&&=j!%As-7}O3S=k!#|O'!$%o:8!#Z33!#~6'=l!uw&!#y}XX!#Z39W!#Z3<]!y9%m!#Z67=nO!#MG,oO!$%r9ZQ<4!w1&p!$#>:!$%r&9x!v[+q!v[$!%Al%!v[%r!v[+!#~D8!$%_&!%A#'=s!$%_8!sY/!tG%!#tw$]!#tw-=t!$%_,=t!t#&!$%_>!#|[,!$%_&!$$V+1!$%_'=s!$%_L`!#9b%_!sn$S=u!#}e+!$%_$_!t/+!$%_<!$$i,?!$$i1!$%_Fa!tR&!#4?$S=v!z`4!'VF-!z]\^!z]:]!z]=!'V,OS=w!$%V4!vo/!uC&_!uC-!#9q1@O4S=xQ!$%QX!u>$S=!&h;,!$%Q'!&VY$=z!$%Q8b!$%Q5={O2S=|O2S=}O2S=~O2S>0O2S>1O2S>2O2S>3O2S>4!$%Q&=xQ>4Q!$%QR1IQ1eO1S>5O3S>6!$%Y$>7O2S>8O2S>9O2S>:O2S>;!$%Y1`!$%Y-S!$%Y1>;!sR3!$%Y+O!$%Y1>:!sR3!$%Y+K!$%Y1>9!sR3!$%Y+G!$%Y1>8!sR3!$%Y+C!$%Y1>7!sR3!$%Y%~!$%Y-!v>$!$%Y8`!#3`-><!$%Y`>5!#s5&!$%V;e!$%Qq!$$:+Q!$#rE6!$#rB!#~V-6!%<`I!#~N<eO3Q!#~8-eO!#~3U~!#~3~!#~3+`!#~3'y!#~39=x!#~3&>3!#~32><!#~3L>2!#~32><!#~3M>1!#~32><!#~3L>0!#~32><!#~3L=~!#~32><!#~3L=}!#~32><!#~3D=yQ=|!wq2!#~38^O!#}E/X!#~3-=zQ={!sl3!#~37]!sl1W!#~3J=w!#~3d>=!s/$!#~3~!#~3p!#z,$=!':#>!#wd&S>>!#~-C>!'o7D!sI$!#yp:!#~-AHQ4@Q4DQ4G!u;6!#~-C!tC;f0!sz$!#~-$f!#~-IG!#CB%!#TR$!#C?3!#Ti&S>!tX$!#~-[D!#CB9C!#CB<I!#~-;>A!uw9!s-$!#~-;<y!#~--}Q1ff0O6S>B!sF&!tD%E!#~-/f!#~-+>C!#~-2EQ7?!#~-0EQ!&Ny$!#}B%>DeS>EQ>D!#~-2FQ;B!#~-:FQ;B!sj/FeS>GQ>FQ!#~-1H!#~-$>H!#~-->I!w&,!sM+ZO2S>J!#~-$>K!sG6bO2S>L!#~-$>M!sG6kO2S>N!#~-$>O!sG6pO2S>P!#~-$>Q!sG6uO2S>R!#~-$>S!sG6zO2S>T!#~-2>U!sQ6{O2S>V!#~-$>W!sG52?O2S>X!#~-$>Y!sG6AO2S>ZQ1I!$BD'!t;$[!#x>$>\O2S>]O2S>^O2S>_O2S>`O2S>aO2S>!vL$cO2fzQ4sQ>KQ>c!%4B$>MQ>b!%4B$>OQ>a!%4B$>QQ>`!%4B$>SQ>_!%4B$>UQ>^!%4B$>WQ>]fa!s1$YQ>\f;!s1$[!#}~,>d!#8<5!uM+!xq$Q5DQ;E!#}~+>!%8e,>J!sG-!#}~&>f!sG-L!sG-!#}~&>!%9-,>N!sG-!#}~&>!$,3,>P!sG-!#}~&>!%9E,>R!sG-!#}~&>!$,T,!xk$!sG'!#}~&>!%9f,>V!sG-!#}~&>!$,u,>X!sG-!#}~3!x^&!sD%j!xg,S>mO!#~',>n!#3b0!#3w$oeQ>oeQ61Q;E!yZ&!#~'~!#~'$>m!#~'&>p!#~'5>qO3S>reQ>!z1$!#~'~,1S!%0M~!%0MV!#~'0!%0Lt!#~'~2spfjO!#~'~!#~'bjO!#~'~!#~'yJO!#~'~!#~'eJO!#~'~!#~'zRO!#~'~!#~'fRO!%4<~!%4<,!&sf%>s!#|`$>s!%3k:!&sf%>t!sO&t!sO>wO2S>u!sO&u!%4<:l!#~'$>v!sO&v!#~'5>weQ>w!%4<$l!#~'$>xeS>yQ>x!#~'%80!#~'$>zeS>{Q>z!#~'/!%,Q$7O4S>|eS>}Q>|!#~'d\!#~'m:!#}5$>~eS?0Q>~!#~'L>q!#~'-?1O7S?2!st%?3dQ?3!#~'?!sd&7p!%+F$!#~'6M!#~'Z?1!#~'YN!#~',?4f1Q?2!#~'9N!#{3&?5!yl$!#~'5>q!#~'4?6Q!&It0Q1SQ!%+7<0Q;YQ!%'o-?7O!#~':!#|d'?6Q!#|V1!#|$$!s\%!#~_0\!{|$!#k8%f!#~'+?8Q!%&i1?!&S:/;c!uv+:!tE,!#DE$2WQ;aO3S?;!u_4!%&=0!%%{,0Q;fQ!%%[-?<O!#~'+!#|I$1O3S?=!t<38@!%%p$?>!t<4!%%J;1Q;lQ!%%&-??!$%p2oQ1SQ?8Q!$~|1?@!%,g%o!#~'&?A!t`4!#~'&X!%4'%?!&SP3!$~r1!$~X,4Q;wQ!$~8,S?C!#~$'!t0,Y!#|[$?D!#~$3!$~c;5Q;yQ!$~C'O2S?E!uh1{!uh'!$|@/S?F!#~$$!tK,hQ;|O3S?G!#~$;YQ<!&^75!$|f,8Q<1Q!$|3'!uW%!#zH2!#}'+!#}}&<4!%6h,!${M&!%6h,!uF0!&<#$?8Q!&:J-!#{l0\Q=!%'J%?H!#yK:!#{l&<M!tJ/Mp+01]!tJ1!#xK8!#{f&!$z6'?I!#{f7!sY0!tA%!#o+$_!#o+-?J!#{f,?J!t#&!#{f>!#vk,!#{f&!#z]+1!#{f'?I!#{fLb!#7E%a!#z:$?K!#wu+!#{f$a!t/+!#{f<!#zp,?!#zp2!#{fEc!tR&b!tR&L!#_M3b!st'!xt%!#{fX`O!#_J8_O!#_J;e!#{fO?M!#{f4!vo/!uC&a!uC-!#7T1@O4S?NQ!#{fX!u>$S?!#\n,!#{f'^!sA%P!#{f8d!#{f5?QO2S?RO2S?SO2S?TO2S?UO2S?VO2S?WO2S?XO2S?Y!#{f&?NQ?YQ!#{fVfO1S?ZO3S?[!#{f$?\O2S?]O2S?^O2S?_O2S?`!#{f1b!#{f-U!#{f1?`!sR3!#{f+Q!#{f1?_!sR3!#{f+M!#{f1?^!sR3!#{f+I!#{f1?]!sR3!#{f+E!#{f1?\!sR3!#{f$p!$~m$!#{i+!vA$!#{i8b!#3c/a!#{i`?ZO!#{iBf!#{i~!#{iC7!#{iN7!#{icf!#{i1fO!#{iT!x;$!#{l~!#{l+b!#{l'{!#{l9?N!#{l&?X!#{l2?a!#{lL?W!#{l2?a!#{lM?V!#{l2?a!#{lL?U!#{l2?a!#{lL?T!#{l2?a!#{lL?S!#{l2?a!#{lD?OQ?R!wq2!#{l8`O!#z~/Z!#{l-?PQ?Q!sl3!#{l7_!sl1Y!#{lJ?M!#{ld?b!s/$!#{l~!#{lp!#wk$?!$kG,!#{l5!#uJ$S?c!#{lC?d!#{lC!sI$!#wV:!#{lAGQ4@Q4EQ4F!u;6!#{lC!tC;f0!sz$!#{l$N!#{l>!''f/!#@i$H!#G?'eQ!#{U^F!#C19E!#C1,!'-,0!u;%S?f!uL9!s-$BS?g!#{D:>Z!#{D,S?hp+01@Q1Nf0O6S?i!sL&!|z%G!#ux$?jQ!#{M%N!#{M+?k!#{M2GQ;!&0f1GQ;!&0f-?leS?mQ?l!#{M2HQ7!&0f;HQ7!&0f-?neS?oQ?nQ!#{M1J!#{M$?p!#{M-?!++2,!sM+ZO2S?r!#{M$?s!sG6bO2S?t!#{M$?u!sG6kO2S?v!#{M$?w!sG6pO2S?x!#{M$?y!sG6uO2S?z!#{M$?{!sG6zO2S?|!#{M2?}!sQ6{O2S?~!#{M$@!+863J!#{M$@1!#{M$@2!sG6AO2S@3!#8Y&O3S@4!#u[$@5O2S@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2f|Q4sQ?sQ@<!$zS$?uQ@;!$zS$?wQ@:!$zS$?yQ@9!$zS$?{Q@8!$zS$?}Q@7!$zS$@0Q@6fc!s1$2Q@5f=!s1$4!#{H,@=!#7p5!uH+!xl$Q!'3K$!#{H'@!&ez,?r!sG-!#{H&@?!sG-t!sG-!#{H&@@!sG-v!sG-!#{H&@A!sG-x!sG-!#{H&@B!sG-z!sG-!#{H&@C!sG-|!sG-!#{H&@!#6N,?~!sG-!#{H&@E!sG,@1!sG-|O2O1S@FO3S@G!sJ-3!sJ-!'P}$!sO%H!#{I&@I!#3j0O2O2S@JeQ@JeQ61!'7C%J!#{I~!#{I&!to'!#{N%@K!#{N5@LO3S@MeQ@MQ!#{N~!#{N%h!#{N~!#{Nbh!#{N~!#{Nwl!#{N~!#{Ncl!#{N~!#{NzL!#{N~!#{NfL!#{N~!#{N{T!#{N~!#{NgT!#{N~!#{N-=!#{N$@N!#z'$@N!#z}:=!#{N$@O!sO&O!sO>wO2S@P!sO&P!#{N:=!#{N$@Q!sO&Q!#{N5@ReQ@R!#{N$=!#{N$@SeS@TQ@S!#{N&:!#{N$@UeS@VQ@U!#{N/!'Cy$7O4S@WeS@XQ@W!#{Nc;j!#{Nl;!$y]%@YeS@ZQ@Y!#{NL@L!#{N-@[O7S@\!st&]dQ@]!#{N?!sd&7p!'?T$!#{N6OQ27Q7NQ!'kS9!'kK4!'kC'!'k;'!'k3'!'k''!'j{+|!s/'!'jvP|Q!'goA@!#nY'Q7YQ!']q,!']a,7]O9S@_!#}y13dQ!']<3!sK,O4S@`O2Q!#~DB@[!#~D,@`!#~DL\!#~D,@af1Q@\!#~D9\Q7oQ@_O1S@b!']i$!#~I8@L!#~I$@!,/1%UO3S@cQ!&$[0Q!#vA-PQ8\Q@_!&392!&&i-!#EJ%\Q7y!tR&dO!#ry%!'D|'|!s@&e!#r|'O!#RC/!uH3;cQ!u@0@cQ!#}]4!&%B,;c!ts5!#}m/!ts%;cQ!tk,!&$g&!tc:!ta0!${{$!#oY&N!$$/+@!$GR,2<!#NP%gQ1!#Y1?!sL%hQ!'EJ-O!#Wo0!xJ,j!v$4!sn&WQ=bO3S@!'EQ>8j!x'6l!x'5j!v6-!'Dv&!v64!t`'oQ@bf1!t`58@!$}O$@j!t`<T!sd$!t`4!$}_+!#LU'o!t`/!'Dz%!t`2!wh1uQ1SQ!wU%!wG;@hQ!'C%-!w927nQ8yQ@bf3!uQ6!$&&&Z!$&&%@k!uZ<WQ8|!uZ6!$~[+!'PX'|!uZ/!'Bw%!uZ3!tW3Y!$%+$@l!tN<XQ93!tN5!%#U,!&/q&93!tN-!%#R&!tN0!$1O0l!w$H=n!w$<!u?0hQ=mO3S@m!u?<[Q9x!u?6!$~9+!&,U&9x!u?/!$~6%!u?1!s~/\Q=t!s~6!$}p+!$'o&=t!s~-!$}]&!s~-!v=0!%}?$!v=D!%|2-O!$+?9^Q?J!to5!$%y,!$+<&><!to-><p+01_!to1!$$y8!$+<&!$$y&S@n!$+<7!sY0!tA%!#wW$a!#wW-@o!$+<,@o!t#&!$+<>!$#A,!$+<&!$'3+1!$+<&S@pQ@n!$+?Ld!#@6%c!$&k$@!#3\+!$+?%c!t2+!$+?/S@r!tl1!$'L+?!$'L1S@s!$+EFe!tX&!,UD5!s=,O4S@t!yJH1!#h:9b!#h:9!,U-9p+01!,U1;S@u!zW7S@v!$+H4!vx/!uI&!vy'S@!#dl$!#;p0@O4S@!%^],9?!#;J%yQ!$+Y7!sL&G!sL&zQ!$+g:!u`$S@!#eF,!$+g'`!sA%|!$+g8f!$+g5@}O2S@~O2SA0O2SA1O2SA2O2SA3O2SA4O2SA5O2SA6!$+g&@xQA!$%>$!$+gRNO1SA7O3SA8!$+g$A9O2SA:O2SA;O2SA<O2SA=O2SA!%r#0d!#j4$A?!$+m%W!'CJ8!-=z=!-=N%SA@!xY&6SAA!xQ$[QA=!t;3ZO2SAB!$,V%S!'C[7!so/C!v+$[QA<!so3bO2SAD!$,s%O!'CH7!so/E!so$]QA;!so3kO2SAF!$-8%K!'C57!so/G!so$_QA:!so3pO2SAH!$-U%G!'B}7!so/I!so$aQA9!so3uO2SAJ!$-r%C!'Bm7!so/KQ4sQ!xf$!$/48d!#6[-ALQ9yQ@^Q1z!sf$!$/<ZA7!$/<CN!$/<~!$/<C8!$/<N8!$/<cN!$/<1N!$/<YC!$/<uSAM!s8$N!z#3{O2SANQ:2f}!'A[7!y|/O!#pa1@!%+J$@yQA5!$/\2!y{+2;!y{&4RQ!'AL'4RO2SAPO6Q@y!t`&4RQ<NQAPQ!'A8$!t|'sQ9BQA4!$/}2!t,,?!{&-!$0,AA3!ut22AO2Q9~fLQ9Cf8Q2A!'8],A!uq0Q!si$FQA2!$022!tX,C!tX+!$0:?@zQA1!$0:2!sl,E!vM-DQ!vB%z!vB4E!vB2JQA0!$0P2!sz,G!sz&!$0X<@{Q@~!v<3KO2SAR!~Q/!#>c,!~X%SASp+01\!'=F7!v_,!t1$|Q@}!t13MO2SAT!t15a!t1/Up!#I1$!'=I5!t1-2O!'=F%Q:Of1QA@!'=A-!sq$!'=;%O4O4SAVO!#xr4!#HK$@v!$1dc!s+$!$1a~!$1ap!$,w$!#Vw1!$1a2!$'^$SAW!$1aCA!-N%D!sI$!$,v:!$1aA!'IM$?Q3IQ!$-A3!$-&&3I!#5L$Y!tA&!$,u'3I!$,u+AZQ!$,A$!$+['!$+:$!$'w$!$'\$!$'A$!$&~$!$&c$!$&>$!$%{$!$%`-@3!#E2$A!$}p%A\O2SA]O2SA^O2SA_O2SA`O2SAaO2SAbO2SAc!$%N,Ac!$%N'Ab!$%N'Aa!$%N'A`!$%N'A_!$%N'A^!$%N'A]!$%N'A\!$%N$A!$}p-A!$}p9!$%3$!$$p$!$$U$!$$:$!$#w$!$#\$!$#A$!#~~$!#~`1@F!#~K&A!#\l1O2O2SAfeQAf!#~K~!#~K7|!#~F&Ag!#f@5AhO3SAieQAiQ!#lY$!#lG$!#l,$!#jEQAh!#jE-AjO7SAk!#jE$AldQAl!#jE?!sd&!#jED!$fmUAjQ!$fmK@af1QAk!#g6<!$c\$AmQ1!#g18Ah!$fT4An!#g15!%ab<0!%ab2A!%Z#/!#4c0!$e5&An!#fH2?!$]o,!#eK<3I!#eK+Ap!%b[2Aq!#db1!uv'r!tE,!#dW4!%bG<0!%bG2AsO!#d0/!$fF%At!t--!#c}3!%bN<1!%bN2Au!#cV7Ap!%bP2Av!#c1'!$f8%Aw!tR-!#bu3!%bB<4!%bB1SAx!#bN'AnQ!#b@4!%b_<5Q=jQ!%b?'O2SAy!#aq5ApQ!%`90SAz!#aL$AnQ!#a>B!$e]4!#a>-=qQ!%`1'O2SA!#8J$H!#`oE!$d<+!#`o&!$d<,SA|!#`r5ApQ!&]S-!#`J57^O4SA}!#`ME!tM,!#`M&!tM0~Q!#^B-@rQ!#\n1!#\/$ApQ!$aN@!#Zz-SB0!u2,SB1!#Z}$!#ZU/!|z'@O4SB!y%$!$_z=A1O2SB3O2SB4O2SB5O2SB6O2SB7!#Xu&B2QB7Q!#XuU3IO1SB8O3SB9!#Xu$B:O2SB;O2SB<O2SB=O2SB>!$^^'!#Xe/!$^T-B!#Y<&!#Wr/!$^J-B!#XI&!#WK/!$^@-B!#Wz&!#V|/!$^6-B!#WS&!#VU/!$^+-B!#W+&!#V-/!$]z'!u]$!#Ul2AL!$]g>SB?!#UTDB8!#UTB3I!#UTj!&]'1Q<OQ<PQ1?Q<Q!s+$R!&\P&J!&\]$TO3Q!&\M0!#V5N9!&\&Y<Y!,&'1!sdQ!&\-;5O6!s|-49O!#WQQi2a4__p!}V%a!vm0!#Wb&3IO3Q1Sf3Q2d!,px$!#s/&dQ1Jf3O2f!+Z6'f3!sU$!#X%1!#X/7!s+$af0Q2kQ3H!#X80ff!zi$O7!u,$!$`P{!#X&+!$`F6B2!$`F&B6!#Wh5!$`FDSB@!sg$BQB5!#WJ5!$`IESBA!sh$DQB4!$`L2AL!$`LLB3!#W@5!$`LDSBB!sg$H!#W;8!$`ODSB!#ew$!#W$9!$`R?SBDQ!#V{1ARQ!#VQ+!$`1'!#V:-ATQ!#Uh+!$_eGB1!$_edB!'f/$!#U&~!#U&vA!&QF,!#U&4!#Rk%SBF!#U&CBG!#U&C!sI$!#U&W!+h;'102!v&$!s'$!vI%!sF~!sFGA!uV&!,vc%!'=/$!,v[[2U!w+BHO3SBI!w/C!sL$J!,v[@!#Xs%!,vV4!'ml$!,u]>Y!tvEKO3SBL!tvC!sL$M!'n_;!s-$BQ4`Q4aQ4nQ4mQ4rQ4qQ4sQ!,oX$!,o=$!,nz$!,n_$!,nD$!,n%$!,m\$!,mA-!,bf$!$\O%BNQ5;O2SBOO2SBPO2SBQO2SBRO2SBSO2SBTO2SBU!,lY,BU!,lY'BT!,lY'BS!,lY'BR!,lY'BQ!,lY'BP!,lY'BO!,lY$!tK$f5Q!,lI:!,hb$!,h:$!,g]$!,g2$!,f_$!,f<$!,ea$!,e>>!$YF%O3Q!,dc7BVeQBVeQ!,d^/!#Yqo!,bl-!$Y5&SBWQ!,bM7BXO3SBYeQBYQ!,6n$!,69$!,5J$!,2S$!#YkKBX!#Yk-BZO7SB[!#Yk$B\dQB\!#Yk?!sd&!,1lB!#YkWBZ!#YkL7mf1QB[!#Yk6!+s^4!#Y^%BX!#Y^4B]!$l11Q!+qR=!+q2'B]Q!+ps1!+o\/!+l;,!'MW'B]!'MW8!sK$?!sK-!%=008GO2Q8Mf0Q!+d~'B]Q!+d[1!+b},B]Q!+bZ18aQ!+^3&B]Q!+]t1:!#=c$!#=4~!#=4p!+$:C:R!#7'D!&q^D!sI$!+$/;!#=%>!+#{G!#:H:BJ!+#{^!+#<-!#9Z:BMQ!'~2A:VQ:WQ!'|Q$!'{k'!'{J$!'{/$!'zl$!'zQ$!'z6$!'ys$!'yN$!'y3-!'s;$!#9L&_Q:qO2SB`O2SBaO2SBbO2SBcO2SBdO2SBeO2SBf!'xK,Bf!'xK'Be!'xK'Bd!'xK'Bc!'xK'Bb!'xK'Ba!'xK'B`!'xK$!tK$f7Q!'x;:!'wx$!'w]$!'wB$!'w#$!'vd$!'vI$!'v-$!'uk;!#9L/!'uE7BgeQBg!'uE}BWQ!'u%7BhO3SBieQBiQ!'c<$!'c&$!'bU$!'`ZQB!#k{/BjO7SB!#k{%BldQB!#k{@Bh!'`Z|B!#k{M;Kf1QB!#k{6!'`4<B!#kn5Bm!'`42!'_4FBm!'_4?!'\W,!&RN'Bm!&RN8!sK$V!sK-!'ZF0;[O2Q;_f0Q!'Ve'BmQ!'VK1!'Tm,BmQ!'T_1;nQ!'Po&BmQ!'Pa1!''~~!''~~!''~<<]!#96Dn!#96Dn!''n~!#96>!''nX!''/-!#91=!'%zA<aQ<bQ!'$K$!'#e'!'#D$!'#%$!&~f$!&~K$!&~0$!&}m$!&}H$!&},-!&w5$!#91&oQ<|O2SBpO2SBqO2SBrO2SBsO2SBtO2SBuO2SBv!&|E,Bv!&|E'Bu!&|E'Bt!&|E'Bs!&|E'Br!&|E'Bq!&|E'Bp!&|E$!tK$f9Q!&|5:!&{r$!&{W$!&{<$!&zy$!&z^$!&zC$!&z$$!&ye;!#91/!&y?7BweQBw!&y?}BWQ!&x{7BxO3SByeQByQ!&g6$!&f|$!&fb$!&dzQBx!#91/zO7SB{!#91%|dQB|!#91@x!&dz|Bz!#91L=Tf1QB{!#915!&dT<Bx!#915}!&dT2!&c~FB}!&c~?!&cG,!%eT'B}!%eT8!sK$]!sK-!&b;0=_O2Q=`f0Q!&a4'B}Q!&`r1!&`D,B}Q!&`61=fQ!&_<&B}Q!&_-1!&>|~!&>|~!&>|<>>!#91D~!#91D~!&>q~!#91>!&>qX!&>2-!#91=!&<}A>BQ>CQ!&;N$!&:h'!&:G$!&:+$!&9i$!&9N$!&93$!&8p$!&8K$!&80-!&2@$!#91%C0Q>\O2SC1O2SC2O2SC3O2SC4O2SC5O2SC6O2SC7!&7P,C7!&7P'C6!&7P'C5!&7P'C4!&7P'C3!&7P'C2!&7P'C1!&7P$!tK$f;Q!&7@:!&6}$!&6b$!&6G$!&6+$!&5i$!&5N$!&53$!&4p;!#91/!&4E7C8eQC8!&4E}BWQ!&4%7C9O3SC:eQC:Q!%z<$!%z&$!%yh$!%x$QC9!#91-C;O7SC<!#91$C=dQC=!#91?!sd&!%x$wC;!#91L?4f1QC<!#915!%wZ<C9!#914C>!%wZ2!%w+FC>!%w+?!%vM,!$81'C>!$818!sK$=!sK-!%uA0??O2Q?@f0Q!%t:'C>Q!%s{1!%sM,C>Q!%s?1?EQ!%rE&C>Q!%r71!%TA~!%TA~!%TA<?c!#91CC!&P|D!sI$!%T6|!#91=!%T6X!%Sf-!#91=!%RmAC@Q?iQ?k!$Jrb!ve%@1!#94-AQ@5O2SCBO2SCCO2SCDO2SCEO2SCFO2SCGO2SCH!$Jl,CH!$Jl'CG!$Jl'CF!$Jl'CE!$Jl'CD!$Jl'CC!$Jl'CB!$Jl$!tK$f=Q!%M+:!$J\R!uV+@HO3SCIQ!%Iy7CJeQC!%Iy~BWQ!%IX7CKO3SCLeQCL!$J8dCK!#8}/MO7SCN!#8}%OdQCO!#8}@K!$J8|CMQ!$J8PCN!#8}5!$J'<CK!#8}5P!$J'2!$IUFCP!$IUQ@f!$IB1!#9F'!$I2'CP!$I22!$H\+!$HO'CP!$HO2!$Gy9@fQ!,H%3!$Gi'CP!$Gi2!$G;,CP!$G;2!$Fe7@fQ!'#x3!sd&!$Fb0!$E|'!$E<7@f!$E<4A}Q!$DAI@fQ!$Cn/CQ!$Cn-@xQ!$B|+!s3$Q!$B|$A>Q!$rj-!$r,-!$qH-!$pc-!$o~-!$oA-!$?}$!$i@'!$h^:!$7t$!$7?-!$6a-!$fI'B3Q!$5R-!$4u-BDQ!$aV=CQ!$aV~!$aV~!$aV{AW!#>vDR!#>vDR!$aKgC@QAYQ!$`kdCAQA\O2SCSO2SCTO2SCUO2SCVO2SCWO2SCXO2SCY!#<d-Y!#<d+X!#<d+W!#<d+V!#<d+U!#<d+T!#<d+S!#<d'A\f=Q!$`BjCIQ!$`+7CZeQCZ!#<V~WQ!$_h7C[O3SC\eQC\!#<Ve[!#<V/]O7SC^!#<V%_dQC_!#<V@[!#<V}]!#<VR^!#<VP[!#<V5`!#<VW`!#<V?!$^N,!#<5+`!#<5F`!#<57Av!#;l/`!#;l>`!#;l5!$[/&C`!#;K2!$C1~!$C1~!$C1<BF!#6]D!/|4D!sI$!$B~~!$B~~!$B~;!/>m%1020101fuO!,0?$_!w$0!%;[5f{Q26fz!%;U4f!+H]'1!/]g9yO1O1SCb!w8E!sI'!%;q2fxO!%;n4fwO!%;k7f}!&A/NO2ei2b3Hfl!u~$b!u~DzQ26fy!u~6y!u~Cx!u~%c!u~Ec!u~;w!u~7v!u~:|!u~Tc3HHI!u~$ci2d3HK!$Qk$di2e3HIN!sP$ei2f4HOUT!s4$f!~H+!z0'!~n2i2g5Hstrm!s5$g!~w7!sU1h3HPB!s3$h!sSEi3HHD!s3$i!sSEj3HPV!s3$j!sSEk2HW!s2$k!sREl2HS!s2$l!sREm3Hsp!s3$m!sS?!,@4$n2Q!we%ni2o3Q2!sl%o!w:Ep3Q2!%GK$p!#7WBi2q3Q!$^F%q!sSEr2Q9!s2$r!ubEs3Q2!$c{$s!t#Et3Q25!s3$t!sSEu3Q!$`C%u!vdEv3P1!u&%vi2w3P18!s3$w!s+$^!s+$Ai2x3HRG!s3$xi2y3lft!s3$yi2z3len!s3$z!s+$0i2{1!{6%{i2|4regs!s4$|o").
Qed.

(** * The loop head, +0x18c -> +0x934 (out) | _tr_stored_block's entry, in the code's terms (zlib 1.4): no store;
    `last` stays in s0 *)
Hypothesis HPBS : 5 <= ds_pending_buf_size ds < 2 ^ 31.

Local Abbreviation lhA := (DStA6a_2.lhA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation b2aA := (DStA6a_2.b2aA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation b2bA := (DStA6a_2.b2bA ROM mem S p zp ds flush ra sp RNG HA HF HPBS).

Definition ai_of (X : deflate_state) : Z := cs_avail_in (ds_strm X).
Definition head14_stop (X : deflate_state) : bool :=
  (cs_avail_out (ds_strm X) <? hdrb X) || DStA6a_2.brk_c ds flush (slen X) (sleft X) (ai_of X).
Definition head14_last (X : deflate_state) : Z := lastA (DStA6a_2.all_c (slen X) (sleft X) (ai_of X)).
Definition head14_pc (X : deflate_state) : word :=
  if head14_stop X then ((waddr! (AddrA.f_deflate_stored + 0x934)) : word) else ((waddr! AddrA.f__tr_stored_block) : word).
Definition HCLOB : list reg := [1; 8; 10; 11; 12; 13; 14; 18; 19; 21; 22]%bv.

Lemma head14A : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs ->
  0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x18c)) : word) m s6a_rom)
           (mkst R (head14_pc X) m s6a_rom)
    /\ HREGSA R
    /\ (head14_stop X = true -> getr R 8 = zw 1)
    /\ (head14_stop X = false ->
        getr R 8 = zw (head14_last X) /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0
        /\ getr R 13 = zw (head14_last X) /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0x2c4)) : word)
        /\ getr R 18 = zw (slen X) /\ getr R 19 = zw (sleft X)
        /\ getr R 21 = zw (ds_strstart X) /\ getr R 22 = zw (ds_block_start X))
    /\ (forall r : reg, reg_in r HCLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hbv Hao Hai Hbs Hss.
  pose proof (hdrb_range X Hbv) as Hh.
  destruct (lhA regs m1 m X HDI HAF HSPL HRG Hbv Hao) as (R1 & Hms1 & HRG1 & A8 & A11 & A12 & A13 & Hfr1).
  unfold DStA6a_2.lhA_pc in Hms1. unfold head14_pc, head14_stop.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (hdrb X)) as [T0|T0]; cbn [orb].
  - exists R1. split; [exact Hms1|]. split; [exact HRG1|]. split; [intros _; exact A8|].
    split; [intros Hc; discriminate Hc|].
    intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
  - assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
    pose proof (slen_range X Hsl ltac:(lia) ltac:(lia)) as (Rs0 & _).
    pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
    assert (Hsln : 0 <= slen X < 65536) by (unfold MAX_STORED in Rs1; lia).
    destruct (b2aA R1 m1 m X HDI HAF HSPL HRG1 A8 A11 A12 A13 Hbs Hss Hai ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HRG2 & B8 & B11 & B18 & B19 & B21 & B22 & Hfr2).
    assert (E19 : DStA6a_2.b2_l X = sleft X) by reflexivity. rewrite E19 in B19.
    destruct (b2bA R2 m1 m X (slen X) (sleft X) HDI HAF HSPL HRG2 B8 B11 B18 B19 Hsln ltac:(unfold sleft; lia) Hai)
      as (R3 & Hms3 & HRG3 & C8 & C18 & C19 & C10 & C11 & Hfr3).
    unfold DStA6a_2.b2bA_pc in Hms3. fold (ai_of X) in Hms3, C10.
    destruct (DStA6a_2.brk_c ds flush (slen X) (sleft X) (ai_of X)) eqn:EB.
    + exists R3. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
      split; [exact HRG3|]. split; [intros _; exact C8|]. split; [intros Hc; discriminate Hc|].
      intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (b2eA R3 m (DStA6a_2.all_c (slen X) (sleft X) (ai_of X)) (slen X) (sleft X) HRG3 C10 C11 C18 C19)
        as (R4 & Hms4 & HRG4 & D8 & D10 & D11 & D12 & D13 & D1 & D18 & D19 & Hfr4).
      exists R4. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
        eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HRG4|]. split; [intros Hc; discriminate Hc|].
      split.
      { intros _. unfold head14_last. repeat (split; [assumption|]).
        split; [rewrite (Hfr4 21%bv eq_refl), (Hfr3 21%bv eq_refl); exact B21|].
        rewrite (Hfr4 22%bv eq_refl), (Hfr3 22%bv eq_refl); exact B22. }
      intros r Hr. rewrite (Hfr4 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

(** * The head under the model's names (zlib 1.4, mmap-port           , rev 2). hbrkA / hlastA keep their 1.3.1
    bodies over the model's sbrk / sbrkB / slast: s2's DU/Zd/ZdSafeStoredAU and ZdGzkStoredAU reuse U's lemmas
    through them by conversion. Against the model's 1.4 `sall` (            's model move M1) they equal the code's
    break test and `last` (head14_stop / head14_last; 1.4's `all`: `len >= left && len - left == avail_in`).
    The head stores nothing at 1.4, so headA keeps the memory *)
Local Abbreviation MINBM := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).

Lemma MINBA_M : (if ds_pending_buf_size ds - 5 <? ds_w_size ds then ds_pending_buf_size ds - 5 else ds_w_size ds) = MINBM.
Proof.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF). unfold MIN. rewrite wrap32_mod.
  destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds)), (Z.ltb_spec (ds_w_size ds) (ds_pending_buf_size ds - 5));
    rewrite Z.mod_small by lia; lia.
Qed.

Definition hbrkA (X : deflate_state) : bool := if flush =? 4 then sbrkB MINBM X else sbrk flush MINBM X.
Definition hlastA (X : deflate_state) : Z := if flush =? 4 then slast X else 0.
Definition hstopA (X : deflate_state) : bool := (cs_avail_out (ds_strm X) <? hdrb X) || hbrkA X.
Definition head_pc (X : deflate_state) : word :=
  if hstopA X then ((waddr! (AddrA.f_deflate_stored + 0x934)) : word) else ((waddr! AddrA.f__tr_stored_block) : word).

Lemma hbrkA_14 : forall X, hbrkA X = DStA6a_2.brk_c ds flush (slen X) (sleft X) (ai_of X).
Proof.
  intros X. unfold hbrkA, DStA6a_2.brk_c, DStA6a_2.all_c, ai_of, sbrkB, sbrk, sall, Z_FINISH, Z_NO_FLUSH.
  rewrite MINBA_M.
  destruct (Z.eqb_spec flush 4) as [F4|F4]; [rewrite F4 | idtac];
    destruct (slen X <? MINBM), (sleft X <=? slen X), (slen X - sleft X =? cs_avail_in (ds_strm X)), (slen X =? 0);
    cbn; try reflexivity; destruct (flush =? 0); reflexivity.
Qed.

Lemma hlastA_14 : forall X, hlastA X = head14_last X.
Proof.
  intros X. unfold hlastA, head14_last, lastA, DStA6a_2.all_c, ai_of, slast, sall.
  destruct (flush =? 4); reflexivity.
Qed.

Lemma hstopA_14 : forall X, hstopA X = head14_stop X.
Proof. intros X. unfold hstopA, head14_stop. rewrite hbrkA_14. reflexivity. Qed.

Lemma head_pc_14 : forall X, head_pc X = head14_pc X.
Proof. intros X. unfold head_pc, head14_pc. rewrite hstopA_14. reflexivity. Qed.

Lemma headA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs ->
  0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x18c)) : word) m s6a_rom)
           (mkst R (head_pc X) m s6a_rom)
    /\ HREGSA R
    /\ (hstopA X = true -> getr R 8 = zw 1)
    /\ (hstopA X = false ->
        getr R 8 = zw (hlastA X) /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0
        /\ getr R 13 = zw (hlastA X) /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0x2c4)) : word)
        /\ getr R 18 = zw (slen X) /\ getr R 19 = zw (sleft X)
        /\ getr R 21 = zw (ds_strstart X) /\ getr R 22 = zw (ds_block_start X))
    /\ (forall r : reg, reg_in r HCLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X. rewrite (head_pc_14 X), (hstopA_14 X), (hlastA_14 X). exact (head14A regs m1 m X).
Qed.

End Walk.
End FXG.
