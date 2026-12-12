(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET     (                    ,                                 +                     the range WITHOUT addr!, as the placed DeflKitF6a): 1 code place(s) where an 11-15 Both image value stood in DECIMAL -> the AU value by name; the family's forms: (the 11-15 image range -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo); the 11-15 image shadow -> rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo); the .got slot / shadow variable -> AddrAU.a___asan_memcpy_2 / AddrAU.d___asan_shadow_memory_dynamic_address = ShadowA.A_SHGOT / A_SHVAR; a call return -> addr! (AddrAU.f__tr_stored_block + 0x39c)); 0 comment place(s) whose 11-15 listing addresses became symbol + offset. retarget_r5 (TOOLS         ,            ): no hex literal to retarget. *)
(*                SPEED EDITION (PROOF ONLY) over my pristine port: (1) the 12-goal all: closer of the b x flush cases (3.96 s) is one goal per sentence, last first, each under abstract (so the Qed checks references only); (2) PROOF-USING PINS (           ;                   ): every Section lemma pinned with the list Set Suggest Proof Using gave for the PRISTINE port (round dsq1), so the closed arity is the pristine one; the closed statements are kernel-compared with the pristine port (cmp/Chk_defl_DStA6a_3). *)
(*     VALUES KEPT (                   decimal-trap rule;                                     ): every decimal literal left in this text's code inside an image range is the 2^16 bound of a stored block's length (len < 2^16, MAX_STORED + 1), a VALUE, not the image floor; the shadow base SHB (and SHB + 1) is outside every image. *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the loop head's end: last = (flush == Z_FINISH && len == left + avail_in), spilled at SP + 224, and the call _tr_stored_block(s, 0, 0, last) (b2eA). Kit: DStA6a_1's (               ). *)
(* both image (                       , the stored re-walk): b2eA and the head's composition (head14A, headA) on the
   both code: the head is +0x174, the out exit +0x708 (s11 = 1), last in s6, len in s5, left in s7; frame 240. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_3 () := KReplay.lz_vm "#$1tC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!u:D!vO>1Z!vH/!tp-4True01C9!trZ2E1:SymEx2Expr2zw!tR@1C56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!sC=pow!w`83and00!s^<2le!v1_8DSLayout6p_strm!y3:x00I!t4[4LibA5ExecF7mstepsF00C<!st[D17b4DUAU3Tr23D6A6Segs6a8s6a_segs!{+fmkst!tpu7s6a_rom!t$n8DStA6a_16HREGSA!~z<4bool00!yA_9!|L%Tac6reg_inK!t;<list!}}4!sF31K!t{A2C!#3N?4BvWfC>!vit33FXG4Walk5lastA!wtn9DeflKit6a<region_facts!x~w?DSTORED_FRAME6a!t2w<!t2,6a!#4O=t!#4Og8p_window!#6A<mulC:!~[[ZlibSpec6zmodel<DeflateState9ds_w_siz!#6jkprev!srkhead!uny<ds_hash!uqm=p_pending_buf!u+y>ds_lit_buf!u-dZ!w,'zp_out!z:<6of_natC!#Bz;length!ugy:cs_out_rev!t/y7ds_strm!y|zcs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#9gw5dsh_K!t%n:!t%&A6a6dka_hiC;!t'h7!x1%A:HIGHMEM_LO!v0x9dsh_flush!~334Znat5Nat2Z9is_nonneg!~X<>pow_po!sN'I!#L&<!#I;<:pow!t6'4!sJ&9micromega9SatDivModCZ_div!sP&!s,&K!#O5:1!#D;;:comparison!tc>7!sL%eI!t`5:ZM!s1';!s\%!w\$!#QR=!#Cy$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#IS=!v>$!#IS<!#WL&2!utF6!t~I1!x:<8B!sq&C!{'@CZ!sT$Checker_sound!#KdA1!sxA=!sx0C!{?<4f!z&5!}y&or00!#?6;4and!#W,=eqbC!s{78eq_ind_r!sD86!sD%!up,5Lists7ListDef6Forall01I!#=:]6!#PT$8sidecond!#QJ`!st+c_denot!#R>h3mkE!w@<3app!#SMiNoVals!ssi2F!#U3i3F0'!wYf9scs!wZo=!z;%_of_rev!#;;73a!#6w$!sA'!#`e53!#aujedK!spi4e!#6M@3nat!sEC1!tZp!stq3!stp:!yci7pins_ok!#={<prod!#cz]!u270K!t<A!#>qF!#=0E!sIF7!#<EH5!spE4!|^kvv!xHi8vb_goalsI!|@@!#6&i8f!t<&!sujrg!u3&!#6~d6!#b@$!u`^!#k~,6acc_in!u\_7!te%F7accs_ok!srg8run_acc!#dpv24dsCB!xFi;entry_state!ung<symexF!#E~%!yBe9sym!tl%!#Cbg6s!uf$!#6=`!ti5!#DWf3run!#{d=N00!#n3@;bv_unsigned!sPA5bv_eq!u%f7reg!|?c!w_+_reg!#4[i7changed!stjsr_pins!u\f5sr_id!vMginv!w?i4s_pc!snf9mem!#G{d!vF+_lo!#\,:x01!#PO;tra!woh6sr_ge!#J>i:!#z2$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*            the placed ASan twin's form (                   rule; the port had it GLOBAL) *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 240).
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
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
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
Proof using HL.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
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
    symexF s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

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
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 240, HB1 : sp - 240 + 240 <= 2 ^ 64 |- _ =>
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
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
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
Local Abbreviation HREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_1.HREGSA S sp).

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
  pose proof HSPL as (L112 & L48 & L56 & L32 & L24 & L40 & L72 & L120 & L88 & L128 & L16 & L64 & L96 & L104 & L8
                      & L80);
  unfold cell in *;
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2);
  let U := fresh "U" in pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U;
  pose proof (ubt_S1 _ _ U) as US1; pose proof (ubt_S8 _ _ U) as US8; pose proof (ubt_strm1 _ _ U) as UT1;
  pose proof (ubt_strm8 _ _ U) as UT8; pose proof (ubt_pb1 _ _ U) as UPB; clear U;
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
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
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


(** * +0x2a8 (both): last = (flush == Z_FINISH) && all (`+0x2a8 seqz a1,a1`, `+0x2ac and s6,a1,a0`), kept in s6
    across the call; _tr_stored_block(s, 0, 0, last), ret +0x2c4 *)
Definition lastA (b : bool) : Z := if (flush =? 4) && b then 1 else 0.

Local Ltac b2e_run v10 v11 :=
  run_gen (DStA6a_2.PHA ++ [(10, ELit v10); (11, ELit v11)]) 12%nat (@nil bool)
    (@nil (option expr)) (@nil (nat * Z)) (@nil Z);
  blk_fin1.

Lemma b2eA : forall regs m (b : bool) len lft,
  HREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if b then 1 else 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (flush - 4) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x2a8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (lastA b) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (lastA b) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x2c4)) : word)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 13; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  ltac2:(KReplay.run1z (kr_t_DStA6a_3 ()) [] "#-??p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8O1O1O1pB1000S1?g003nS1@Q1@g004LS1A!s\%4fS1Bf3g005mS1CQ!tc$6PS1D!tQ$!tv$EO1S1Fg006nS1GO3S1HO2S1Ig007JS1Jg008TS1KO1O3S1LQ!t&$Q1Bf4Q!sx$Q1DQ11!ss&MO1S1NQ!sn%OO2S1PQ!si$92S1Q!sQ$!sN$R!s1$!ur$SO2O1S1TO3S1U!t+,5!t+1E!v;%V!t%&WO2Q1Jf3!tc%X!s],6!s]1!t^$YO1S1Z!s`&[!s`0\!s`,7!s`-!wV$]!sX&^!sX$p,1S!sZ%_!sZ,8!sZ-!xG+1!xJ+`O1S1a!s2%b!st&c!st$!sX1!s%G1!s%O!tN&dO1S1e!s2%f!yJ%!s$1S1g!s=7!sI1hO1S1iO3S1j!up,9!up11!x;&k!sY%l!uc&m!uc$g009OS1ng009lS1op,1Sg00:IS1p!sg'!u$&q!x#'!s6&rO2S1sO2S1tQ1h!y@%uO3S1v!tY,:!tY-kO1S1w!tL&x!w1&np,1S!wj4!sQ$y!t5%z!s,%{O2S1|O1S1}O3S1~!t2,;!ue1EO1S20O1S21!t:%22!t:'Q1oQ1|Q!u'$23!u''24O3S25!sw,<!zf1!y;%26!st&7!u049O1S28!sr%9O3S2:!sr,=!wR4`O1S2;!sz%<!sz&=!v+620!sJ%>!t#%?O3S2@!t#,>!t#-yO1S2A!sr&B!{',gO1S2CO1S2DO3S2E!sd,?!sd'q!s\&F!s\&Qp,2sp!{i4e!z3-2GO2S2HO1S2IO3S2Jg00:fS2Kg00;AS2L!|O=!{h%8O!{272M!tI$O2S2NQ2L!tV&pQ!z6&fO1S2OO2S2PO2S2QO2S2RQ2KQ2LQ1K!~`$2S2S!s5$!yk6!tK%!s++Y!tO7TO2Q!t+%UO2S2V!t++g00;]S2Wp,1pO1O2S2X!t6%Q!s:'!t;4d!t#/Y!t#+ZO2S2[!u,-5flushO2S2\!uk$!s6%Q1RO2S2]O2S2^g00<iS2_Q1=Q1=Q!w-$=CS2`g00>QS2ap,3RNGg00?lS2bp,2fxfE!xO$;!u{=!s%+!s>+z!v-3c!s73d!yC&efDg00A3S2fO5Q!tA'0!tA4!w8/2!s211!te1MO1S2!#5FD2h!tP&ifDQ2fO5O4S2j!v1%BMS2kp,1S!yP$f0O3S2lQ2K!{[,0!|A,2gO!~|'mO2S2n!{c$!#<6$2o!s\3H!#9\02p!sG3O!|L&!sg&q!tE;1a!tE+r!sY1s!tx<;!sY+tO2S2u!s\/v!t7<3!s\+wO2!w_7!wb'!xT5x!s_&yO3S2z!t03WO2S2{Q1JfCO1O3!sE3[O2S2|Q1JfB!sE$16Q15O1S2}Q1Ag00ChS2~g00DHS30f0g00EUS31Q2}Q2wQ!s/%1H!s/'O!s/&2r!s/'t!s/'mg00F5S32Q2}O1O3O3O3S33!s/'4O2g00FUS35O3S36!ts,2f1O2S37Q1BfGf1O2O3!#C3$i201rpB1120O2O2O2S38!s/%!s$'i211RpB0121O2i223Hfl!sW$2i235Hstrm!s5$3i242HS!s2$4i253Hsp!s3$5i262Q2!s2$6i273Q19!s3$7i283Q26!s3$8i293Q25!s3$9i2:3Q20!s3$:i2;2Q!sY%;i2<3Q18!s3$<i2=3Q24!s3$=i2>2Q!s?%>i2?3P23!s3$?i2@3P21!s3$@S39i2A3P1!s6%AS3:i2B3P1!t:%Bi2C3lft!s3$Ci2D3len!s3$Di2E1!u`%Ei2F4regs!s4$FQ1=Q1?Q1@!s%$!#Ef'P!#9Q$Q1SQ!#E%%3;O3S3<Q3!uB%A!t@%!t9%!t2%!t,%!s}Ir!s}+=O3S3>!s}+S3?!t$aq!t$+@O3S3A!t$-B!t$a!}Z'!t,&CO3S3D!t,-E!t,aK!t$+FO3S3G!t$-H!t$O!s}%I!#?8&!#D%$3IO3S3JQ3:!sqN3JQ3<Q1XQ1\Q1_Q1jQ1vQ1~Q25Q2:Q2@Q2EQ2JQ2RQ2VQ2[Q2^Q!#;:,Q2j!s+$!#7x,2nQ!tW%K!s@$p!s+$q!s+$!#6L,2u!sL&LQ!~,3!~$'!t{$!s+%!|6%!|U%!}6%!}I%7!s+$!|a%!vg%!uq%;!s+$<!s+$=!s+$>!s+$!z5%@!s+$!{CO3JQ!zqP3JQ!zGP3JQ!ypP3JQ!yFJ2~!sY&!#<s-4O3!#6w+!#PD'FQ1Gg00G5S3M!s7%O2dO3!#;W$!sn$f3!|/,Ki2G1bn0112G00020000!#9Q$!t#'!#Pf'NQ1GQ!sz&N!sz-1Q!#B7+!{|$!sd/!#Pj'V!sd-V!sd,f4!sV1!#Pf'Z!sV-Z!sV3f4!v#09!#;p1:Q!#Qq1!sD3cO2Q1i!s>5mO2Q1u!s>&~!sD222O2Q24!s\427O2Q2!tR52=O2Q2?!s>5BO2Q2D!ul/:Q2FO2Q2IO3!|S1!}[1`Q!#Ee&!#DE'<Q2ef;Q!#DY12i!s:&O4!~661Jg00GXS3Nf:!#3x$O!ts%!~D?!sI'!#@A,!#@7$9!w#1!#@,$8!s;%}Q!#>Z'!#>Q$>!#>Q-!{H$0!ug1!#3B0f0!vB,<!xC@=!xC:=!xC2!s>-xO2Q1}!s>4!xU9=!xU12@!sD3!xC5=!xC=!sa->!u/:>!u/:>!u/:>!u/:>!z^:>!z^1!#Qu->!u/9!zJD@Q2ef?!zJ6?!zJ?Q3Nf>!zE%P!zEEP!zE;=!zE7<!zE:B!#E|$Q!zHY@!wy$S3R!w|$S3S!vw0A!x#:A!x#:A!x#:A!x#:A!#3_9A!zB7A!x9;!s_-B!u#:B!u#:B!u#:B!u#:B!u#:B!u#7B!u#7!z8DDQ2efC!z86C!z8CB!z8%T!z8ET!z8;A!z87@!z8:F!#5W\D!wn:E!wn:E!wn:E!wn:E!wn:E!wn7E!wn9!s]-F!te$S3U!th$S3V!sD222O2S3W!tn$S3X!sD37O2S3Y!tt$S3Z!sD3=O2S3[!tz$S3\!sD3BO2S3]!u$$S3^!sA0FO2S3_!u-$S3`!ywLHQ2efG!yw6G!ywCF!yw%a!ywEa!yw;E!yw7D!yw:J!yw]H!y_:I!y_:I!y_:I!y_:I!y_7I!y_5!s[0J!tK:J!tK:J!tK:J!tK7J!tK3!xwDLQ2efK!xw6K!xwCJ!xw%b!xwEb!xw;I!xw7H!xw:N!xw]L!w::M!w::M!w::M!w:7M!w:5!sY-N!t1:N!t1:N!t17N!t11!xCDPQ2efO!x/$S3c!xF1O!xFCN!xF%d!xFEd!xF;MO1O3S3e!xI3L!s>%f!xL6R!xL%S3g!xOWP!w+:Q!w+:Q!w+7Q!w+3!sW-R!so:R!so7R!so/!wsDTQ2efS!ws&h!ws1S!wsCR!ws%i!wsEi!ws;Q!w[%j!ws3P!s>%k!ws6V!#EE$l!}DYT!vj:U!vj7U!vj1!sU-V!sU7V!sU,!w?DXQ2efW!w?&m!w?1W!w?CV!w?%n!w?En!w?;U!w#%o!w?3T!s>%p!w?6Z!#5Z\X!vM7Y!vM,g00I;p,3ROMp,3mem!#W5$1pp,2zpp,2ds!#Xe&p,2rap,2spg00J]S3qg00LAS3rp,2HHO<!uf$KQ2LQ3q!#wM%Q2QO2S3!v:$!#v&%Kg00MbS3t!#v2$N>S3u!#v2&!#v/%!s7'g00OLS3vQ1qg00Oi!t]$O!zC$wO!#v+$O2S3x!tG,!sy$QIS3y!sy3!s7&Q!s`0z!s`2RUS3{!s`3!s7&Q!tV'Sa!tV+!sq-|!sq2UDS3}!sq3}!sq+g00VW!sn&!#\^$!sq,~!sn$[!sw2X<S40!w\$!sx-!s8+Q1ng00YHg00YhS41!$2h$ZHg00[iS42!u%'1O2S43O1S44g00]GQ!sA0!tS,45!tJ/^jS46!tJ,3t!tJ$!s8'g00`5!t?%aM!sw<7O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O!~J$3sQ4>!}~D]Q2ef\!}~%4?!}~1\!}~C[!}~$4@!}~D!sI+!}~4Z!#@T6Y!#@T9_!}xT!u{&!|E$4=!v+DaQ2ef`!#CW5!s:%O4S4A!v+<_!v+%B!v+EB!v+;^!v+7]!v+:c!v+5S4C!v/B!u~&KQ3xQ4<!v/DeQ2efd!v/6d!y2Cc!v+%D!v+ED!v+;b!v+7a!v+:g!y2U!ux%KQ3zQ4;!v%DiQ2efh!v%6h!v%Cg!v%%E!v%EE!v%;f!v%7e!v%:k!v%U!ux%KQ3|Q4:!v%DmQ2efl!v%6l!v%C!$:w$4F!v%EF!v%;j!v%7i!v%:o!v%U!ux%KQ3~Q49!v%DqQ2efp!v%6p!v%Co!v%%G!v%EG!v%;n!v%7m!v%:s!v%U!ux%KQ2[Q48!v%DuQ2eft!v%6t!v%Cs!v%%H!v%EH!v%;r!v%7q!v%:w!v%T!ux&KQ45Q47!v%DyQ2efx!v%6x!v%Cw!v%%I!v%EI!v%;v!v%7u!v%:{!v%T!ux$g00bl!#FoRQ3qQ!#Fe0LQ1KQ3r!#Bg$3rQ3qO2O2g00dG!t']A!t''g00ed!$A^'!t&%!$@=51!$?J%S4JO2S4K!tQ&g>!tQT2MQ2G!uV+^g00h]Q!#DV$L!uc&44O2S4Mg00iBS4NQ1qQ2OO2S4OQ3tQ1KQ1qO2S4P!sU&2O!#DW%KQ2PO2!wm%S4Q!s/'R!sN&!s\%Sg00ijS4Tg00jFS4U!t,%f1O3pB0000i2H2Ha!x;$HS4VQ4SQ4T!t9'!t-+!xu$HS4WQ!to%1rO2S4XQ!td+1r!td+1s!td,Y!s/'Z!t#&!tO%1r!tO,!tI'[!tI01sO2S4\!tL1]!tL&!w\%^!tL,4J!tL+4K!tL,_!s/'`!tL04J!tL5a!tL0!sk,!tI'bg00jjS4c!$Es$!tl$dQ2SQ4\!u$'t!sZ-!tD$eQ4c!$Kx'4f!sN'|O2!s\,23!s\3gf3g00k[S4hg00l5g00l[!x?'O2Q4PeS4iO1S4jQ4_f6Q!s3%kQ4Yf9!s3&lQ4QQ1@Q32g00m<S4mO1g00mhS4nQ!s3&nHQ1@f1O2S4og00nfS4pQ1@!sB$oDS4qg00ohS4r!s;&10SS4sg0112S4tQ4tg011RS4ug0122S4vQ!sQ&Q4sQ!sG$Q!sB%VS4w!sB:3:S4xQ1@g013eS4yQ1@Q1KO2S4zg014HS4{g014o!s>$3O2S4|O4g015RS4}O7S4~Q!t&9Q!s}$Q4|Q4{Q!s~&RO2S50O4Q!sa$51O7g0162S52Q4t!uX$6TS53!su9!t4Ag0178S54Q4z!t-&Q!soYQ54!t}'!$7V%2!swlqO2S55!sulr!tinS!sr,!s[F!x3+!s$-8g017_!sa,uO2S56g018Af0f2Q4hQ2~g0193S57O2S58Q1A!s9&Sf0f2O2Q57O3dg01:!$6>$Kf1O3O4S59i2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x1pB012LQ1@!#:w'f0O2S5:Q2Lf0!zO&;O2g01:^S5<Q1A!}I$Q1KO3Q!s6/!xz&!s;1q!s62r!s62S!#]0%!s3$R!#w--!#51,Lf0!#:T&f=O2i2M7__arith!uB$Mi2N7__sat34!s7$Ni2O!s7&2!s7$Oi2P!s7&0!s7$Pi2Q!s7%27!s7$Qi2R!s7&8!s7$Ri2S!s7&9!s7$S!s_'T!sp&1!s7$T!t/'U!s=&3!s7$U!tW'V4cstr!s4$V!up+!$8z+KO3S5=!s?6!vl'S5>!sD6qO3S5?!s?6rO3S5@!s?6SO3S5A!s<3RO3S5BO2S5CO2S5DO2S5EO2S5FO2Q2!$^@+p+01A!$Q\&!$</%0!$</,!$<&5!#EBAp+01CQ2ep+01B!#EH4!s=,O4S5G!#EN8!tV$g01;8S5Hg01;VS5I!$<v/S5J!|D$!tx00!s#$!tx&S5K!#F2C!sI+!#F22p+01@!#F56~!#F58p+01E!#F8:S5L!#F;8!sK$Bf}!wT0@!wT$S5MQ3I!|b%5=Q5F!w=0!vV@Q5HQ5JQ57!v=BNO3S5O!v@C!sL$PQ!u9;f1Q5=g01<3S5Q!#4g$Q1@!y:GE!y:&D!y:9!$ZB'5R!ubCI!#3v$2S5S!ulETO3S5U!ulC!sL$!#iO$!y17B!y16!|X$!y4=G!y4=W!vy9i2W!#IG%B012Wg01<QS5X!~E0@!yQ0D!$\<+Qf0!$O+&5YO3!si%f{!#8T$6S5Z!s_0C!s_%3FO3S5[!wd$!sv$!sB$!uO$!zX$f3f0f{fzfvfrfnfjfffbf^fZfYfUfQf=f5OE!zf1!x&EQ!$P}%S5\!x'E]!~0E]O3Q!vp;epB212A!#9i'0O6i2X1E!sF$Xf0O1Q5F!}$$>Q5!u@=!|C;5P!tH<f0!sz$Q!#B:,!|5JG!|5&F!|59F!|5+^!to-!{F:!{8>D!{8:C!{8=I!{8=_!u|9!zD%Q!{&@F!zI%!zs-}!vP'!zx%`!sU0E!zx&CO3S5ap+01H!sl$!{&+!z}$Bf5f0f}f|fxftfpflfhfdf`f\f[fWfSf?f7!zx3!vm-!zx<!$Y~,S5b!z}Ec!z}EcO3Q!v];!z}6!zx/E!zx$?Q5D!u@<!zx?!tC:f0!sz$!zx%q!zsJI!zs&H!zs9H!zs+dQ!zs_F!zs:E!zs=K!zs=eO!zs\H!zs3p!#=_$q!zq%f!sS0G!zq&@O3S5g!tc$!zv+G!zv+Df7f0!sm$f~!#6p3]fYfUfAf9!zt3!vn-!zt<!$bv$S5h!zoE!$,`D!sI$!vY;!zoBD!zo$@Q5C!u;<!zo?!tC:f0!sz$!zo%r!zoJK!zo&J!zo9J!zo+!$b$,!zoVH!zo:G!zo=M!zo=kO!zo\J!zo7BQ1r!zo%l!sS0I!zo&=O3S5mp+01N!sj$!sB$!zt+Ff9!zo%!#Jr$!#6j3_f[fWfCf;!zr3!$es6!zr3!$kl$S5n!zrEo!zrEoO3Q!v\;!zrBC!zr$AQ5B!u;<!zr?!tC:f0!sz$!zr%S!zrJM!zr&L!zr9L!zr+pQ!zr_J!zr:I!zr=O!zr=qO!zr>S5r!zuAL!zu3S5sp!#Fw$S!zx%t!sV0K!sV$S5uQ3;O3S5vp+01Q!sp$p!#6v&!{$$Hf;!z{%!#Fq$!#6q3af]fYfEf=!z{3!vz-!z{<!$th$S5w!z{Ex!z{ExO3Q!ve;!z{BB!yy'RQ!w04!vg+R!vg%y!tA&5uQ1TO3S5zp+01R!vZ~!vZ8R!vZ&{!vZE|!vZE|!vZ[n20!t>%10211000!s'$i2Y1H!sK$Y!sK=!sF~!sF,B!wt'MQ!%'i'!#V9\35!w1B}O3S5~!w4C}O3S60!#V9@Q!#V4:!#PIDS!tvD61O3S62!tvB!sL%!#PD<!#3p$Q5ZQ!#Ry$Kp!#Ry~!#Ry+\!uVE4!{YD!sI$!#RnM!#35-!#RiF!xs:60!#Ri^!#Ky-!x,;6!#M><!ww'`Q!#Ox$Np!#Ox~!#Ox+b!wwE5!wwE5!#Oh~!ww@!#OhW!#H|-!wr?!#MtAfQ!#Ly$Qp!#Ly~!#Ly/h!wuE6!wuE6!#Ln~!wu@!#LnW!#F#-!wu?!#JzAlQ!#J#$Tp!#J#~!#J#2n!wxE7!wxE7!#It~!wx@!#ItW!#A]-!wx?!#H$@68Q5tQ!#G#$Wp!#CK~!#CK2w!w{E9!w{E9!#Ftg68Q5yQ!#FI$X!u|~!u|5{!u|E:!u|E:!#F>p!sF$!#F9~!#F9G!#yY%1020101fyO!#|n$X!w$0!#Rb9@Q2ef~!$?~5~!$?~B}O1O1S6;!w;E!sI'!$?~3|!#xo6{!#Ru<B!$@%P!x?%!$gYD~Q2ef}!uz6}!uzC|!uz%<!uzE<!uz;{!uz7z!uz=A!uzRi2Z3HHI!v%$Zi2[3HKF!s3$[i2\3HIN!sP$\i2]4HOUT!s4$]f1f0O2!z2-12!s/$!zP'!s+$3!sL+1!sL9i2^3HPB!s3$^!sSE_3HHD!s3$_!sSE`3HPV!s3$`!sSEa2HW!s2$a!sRC!s+$4!sLH5!sL?2!sL'!#3I$7!sR'1!vo?8!tFH9!sLH:!t@+!sL?;!srH<!srH=!sLH>!vTH?!s+$@!s+$A!s+$Bi2b3HRG!s3$b!s+$C!s+$!yH%!s>%!#y~$Fi2c?b2eA_subproof1!tP%c!~e$!%GD-G!%LAOg01<mS6=g01=NS6>g01>\S6?Q2afCg01?hS6@fDg01A2!t0$1Q1@p,1S!s0%Q2H!s9'!#[y%!s=&!%be&32Q!$/Z$!%XV%6Ag01AOS6BO3S6Cg01B\S6Dg01CeS6EO4S6FO3O2g01DoS6G!tV$Q6FQ32Q6>O1O4S6HeS6IQ6Hg01F<Q6>Q!t}%DQ6@fEQ6CQ6DQ!sq%JO3!s_'f0O4Q!sv%DQ6J!sv/KeS6LQ6Kg01GPS6M!#4M%!%1G$^O2S6N!%_T-6O!#51+!sJ%cO2S6P!%:y$6Q!sD3mO2S6RQ1uO3S6SQ2KQ!%27$!%1w$!%1_$!%1G$3^!s+$`!sh3HO2S6T!%PE$6U!sD3OO2S6VQ1Jg01GkS6W!%pm$6X!t|%YQ4TO2S6ZO2S6[O2S6\O2S6]O2S6!uS$_O2S6`O2S6aO2S6bO2f>Q6MQ6QQ6bf=!s1$SQ6af<Q6MQ3VQ6`f;!s1$XQ6_f:!s1$ZQ6^f9!s1$\Q6]f8!s1$^Q6\f7!s1$`Q6[f6!ss$UQ6ZfB!s1$YQ4TfAQ1GO4S6cO4!s$5!ud,!wL$g01HIS6dQ6@fF!xZ0eg01ISS6fg01JaS6gQ!s%~gg01K@S6h!#;s$iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79!%Pm$S7:!vh-PQ1JQ6dQ!vS$K_S7;Q1hO1S7<!sT'=!sT-R!sT/LmS7>g01N;S7?Q79!$S,$7<O2S7@!sd'A!sd,3U!sd+Q7>Q79Q7;Q1{O1O2S7B!sW'C!sW-W!sW1?Q7B!t3/D!sZ'E!sZ-Y!t3628!t3%F!sW'G!sW-[!sW7>!sW%H!sW'I!sW-]!sW-;Q2CO1S7J!sO'K!sO-_!sO,6fQ6gQ!wN%LO1S7M!sW'N!v}-T!t$0!#J'%O1S7OO!xN$PO3S7!#3\,!~J$!sW,6XO1S7R!%VD%!~J$7S!#Au6S7TeQ7Teg01OIS7UQ6efFQ31g01PWS7V!$AT$Q7S7WO2S7Xg01RES7YQ1@Q7WQ1]Q79O4S7ZQ31Q7XQ!s@,bQ7<O4S7[!s@4lQ7@O4S7\!s@4wQ7BO4S7]!s@321Q7DO4S7^!s@46Q7FO4S7_!s@4<Q7HO4S7`!s@4AQ7JO4S7a!tP4qQ7MO4S7b!s@4FQ7OO4S7c!s@4NQ7RO4Q32Q7!w=$dO3S7e!#:|&!s$/S7fO3S7geQ7gQ6MQ2KQ2SQ3t!%xX7!s%~!s%g:O1!s$~!s$8S7hO1S7iO2S7j!$~%$2!$dy&2HO2S7kQ3tQ2HQ!sJ%lO2S7m!sM'\!w/$!#x}&D!&$r$7nO2S7oO2S7p!sO'X!sk$!#@;&!sq%qO2S7r!|X&sO2S7tO2!x1$SQ7jQ4LQ4MQ4OQ4RQ4VQ4WQ4XQ4ZQ4[Q4]Q4^Q4`Q4aQ4bQ4dQ4eQ4fQ4gQ4jQ4_Q4kQ4YQ4lQ4Qp-0Q1@Q32Q4mO1Q!$][%Q4oQ!$]J%Q4q!$V58!$]+7Q4~g01Re!sB7f3O6S7uO7Q!$[^%Q4~O8Q56Q5!$Qc$!#M`$J!s+$KpB012Li2d4__p!$UG$dS7v!t~&2KQ5:f!%,'&Kf!$K7$00!$T%%!s+$dS7wf0Q2Up,1SfBO!$RB$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s>-T!sP-U!sb-V!wH~!wH`7!$[e@g01SIS7!$`S'y!vm$TO2O3Q4{g01SlQ1@Q55Q10Q1f!#8v$y!$[]'!x&,!$`FCTOS7z!t/&!{9%{!$aY&7|!xgC!x_%!x\+f1!xW$nf0Q!&,e'O2Q3tf!|='}!xn5f0Q2S!xkyO4Q6MQ7mQ7t!s/$kQ7l!}I~!}Ia!wp@!xn%MO2Q4{Q4|!$ac&!}^1!sh@z!yN%U6!yi1GO2O3S7~!yQ'!x_QQ2LQ2Mf0O2!~D,Q1Qf1!t#$S80!~O7f0Q2!$t/$fC!~M~!~M~!~Mt!$ko%!}xT7~Q7zQ!}h+!}eWf0!}],Q80!}^$!wz9N!wzz!}\&pQ7sQ6MQ2\Q7o!x6kQ7vQ!#9V$]!#iM'@!z3~!z3~!z3X51!#8[LQ!#8V+n!$nN'!yiU5;!#8A'n!ya;\!wS}!yd&rQ4T!yd$XQ7q!yduZ!#D6'fA!#4r~!#4r~!#4rr!#@<2Y!#@<%!#5,7!#?B_Y!#?B+!#?8:X!wg~O4Q1G!#\a-!#K3&g01UYS81Q6@fG!#\^-82Q78O2S83!#6f%3Q7iO2!#Kq181Q82Q7LO2S84!sO&4!sO=6gQ7LO1S85O2S86!sW&6!}t%!sW:85O1S87O2S88!sW&8!t0'4T!#US'89eQ89eg01VcQ82Q31Q7Vg01X2S8:Q1@O2S8;Q7YQ!s4$Q7!sj$4S8<Q31Q!s@0L!s@&=!s@385Q7nO4S8>!s@47!sZ&?Q32Q8;O1S8@!#S0'8AO2S8BeS8CQ8BQ1GQ4TeQ4Teg01XQQ6@fH!w@-Q8!tz$DeS8EQ8DQ1Gg01Y`Q2afHQ6@fI!sR/32!u\%ZoS8FQ2~O2O1S8GO4S8HeS8IQ8HQ6=Q7V!s%$W!u~&JQ8:O2S8KQ8KQ7VQ!s7$p-0f0!sM+p-0f1g01\;!#vw%7YQ1<!ue$JQ1nQ!#c$$O!tZ-f1O2f0O2O1f2O4O2i2e1yi2f1si2g1kn200112e00012112f12gi2h1ai2i1n!sD&h!sD'e12i!|\$hO2g01]FS8L!tW&6@fJ!uy28KO1S8MO3S8NeS8OQ8NQ4hQ4n!s@&PQ8MO2S8QQ1AQ8Pg01^RS8RQ2ag01__S8SQ6sQ57Q32Q2~!#lD%>Q7WO1O1S8Tg01a8S8UQ2dQ7fQ8AQ41Q1@Q6!xG$VQ8GO5S8WO7S8XQ!tV%YdQ8Yg01bJS8Zp,2fxQ2aQ!t7%!t4'8T!st&8GfLQ6AQ6B!uL%Q2d!%mj&g01c[S8[Q7;Q2hO1S8!#\Y$WQ6fQ6hO1!s4&7;Q2xO1S8]!s7'M!sN-jO1S8^!s7-kO1S8_!s7-lO1S8`!s7-mO1S8a!s7-nO1S8b!t+'9!s/'B!s84;Q1K!tf/!s4<6fQ6uO1S8c!s7-vO1S8d!s7-wO1S8e!s7-!u]$f!sx'@!s/'J!s/'D!sR-|O1S8g!tL<~!th,<!s/'F!s/'H!sO,73!s]/74!s405!s406!s407!yc%!y`$!#_%48h!s;5!s$?S8iQ32g01djS8jO1Q6gQ87O1S8kQ!#4@$!#4}'!#4l'!#4['8?Q!#4d16!#\&$2Q7!#lU$8lO4!sJ4g!y|%!sB8i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=9!y>972!s=93!s=94!s=95!s=96!s=97!s=%!#<t+!s$cS8mQ32Q8F!~0&VQ8FQ8F!#<_$n!sA3KQ7W!sA%oO9S8pQ!#|}%!#:b%4h!#=M$f6S8qQ4n!#}A$2S8r!u9$!s9+Q!s`,O4S8sO2S8tQ1AQ8rg01gES8u!#9M+!#:^,8TQ8W!s`+8Q8sO3dQ58g01hLS8vQ16f0O1Q16f1O1Q!#q1%6f2O1f1f0!%9<&g01hjS8wf3f2O2Q!s/$1O2O3S8x!#FB$!sN%Q8w!&ZD$!s/%0O2!sh&6f3O1!sA$!$4k%S8yQ8x!sB&4O1!t$$!sB&g01iTf2!tO%f0!$48'0012!s-%0i2j2b!$5>$ji2k2b!#f>$k!s+$iS8zQ!uR48ypB112j!s+$k!s+$iS8{f0Q1;Q2eQ1JQ2dO1S8|Q4hQ1@Q2dO2!uM+!sK%!uO$Q1;Q8|O2O3dO!%;_$YS8}f6f5f4f3f2Q5QQ8PQ8M!s+$!#@<,M!#G}/~f0O3i2l1l!u'$lS90f1Q8Xf0O6ON!$:V-g01j8S91Q8~g01kCS92Q8pO1S93f0O3S9!#I?$}Q1AQ2~Q!&`+$1lMS95g01m[S96Q7fg01niS97O2Q9!%}'$35O3S98!#wv&7Q1Bf!$hK%S99!$9[-!tS$202S9:Q2afLQ8~Q8pO4!$<@7MQ2ef!$j^$S9;!$<C,!#ws$8~g021<S9<!u;&=O2O1g022DS9>Q8~fLg023QS9?!sG&@O3!$<z%O2S9AO!$;$,!$=u/91Q6@fN!w+/9BQ!vC'C!vC&!ug2P!ug'D!ug2Q!ub%MQ9B!ub=NQ2efM!ub&E!ub49BQ!uU%Q9>Q9BfMQ!uC2F!uC,!$@8COQ2efN!$@85N!$nj&9!$b|,!&j&$!$?|4!&hH$!$?q$!&,+$!&+r7Q!$nC;9HO!$?S7S9If0!wP0P!wP0J!wP+K!wP,!&,y0!w<,OQ9J!w<5!&0N/!w$&J!w$/JfO!w$3L!#P_&!tb%Q!tb0MQ93f1O3S9N!y431B!#5:$Q1BfS!y:'O!t|9PQ9M!y:=QQ2efP!y:&P!s=+1!u8'M!u8/MfP!u83QO!$FDDSQ2efR!y26R!y2+R!y2Rj!s+$!&-16U!y2=S!y2;Tf0!wH&S!wH0UQ93f3O3S9V!wH66!wH$3lO3S9W!wB9SQ6@fT!sz0X!yP6!&2'+4!w>'X!w>/XfS!w>3Y!#W/%!ta17!y''W!y''Z!tg9TQ6@fU!tg0[!y;=UQ2efT!y;&\!s=+5!t{'[!t{/[fT!t{3]!y9DWQ2efV!y96V!y9+^!y9R!sJ$!&0'7Yf!xd$_!y<9`!y<;af0!w639!w6$9_O3S9b!w09WQ6@fX!w00c!xq6!&3]+8!vt'c!vt/cfW!vt3d!t3,XQ6@fY!t30e!t3$S9f!w68YQ2efX!x@&g!s=+9!tJ'e!tJ/efX!tJ/S9h!x>D[Q2efZ!x>6Z!sk+i!x>Q!w:%!$QP$!&&R%!s;+|Q1JfXO!$QP7f]!~o=j!xY;kf0!vx&ZQ6@f[!vx0l!vx&m!up8\Q2ef[!vx&n!s=+<!$8<&@f\!st0o!w0/of[!w01p!t20!&-s,=Q1J!#Ya$9q!&-{'S9rf0i2m1x!uA$m!sc@!t[%]!t[0sQ8\!t[+sf\Q32Q8!%zc%!$Vn%!ui6^Q2ef]!x[1>Q9q!s:&O4!wB%ef0O1S9tQ9rQ8zQ!#F\'iQ9q!#FT&h!#FT2i!#FT'9q!#FT09u!}>'C!sP$h!&jV&;!sm$dO3Q9qO3S9vQ5QQ1<Q9q!yC$!u76`Q2ef_!wz&w!s=+@f0!s<&O4!vo$Gf1Q2if0O6S9x!sp8_Q2ef^!v%1?Q2i!s:&O4S9yg024ZS9z!|P,!&0w-!{rS_!{r7!&0j$!&0/&S9{!{O7S9|f@Q6M!u?0!uu/Q2i!uv+S9}!tN$!&n;,@O3S9!&mB0@Q2mO2S:0Q!'+|+:1!sI21HO2S:!'-y/:3!sJ3OO2S:4!sm/5!t83rO2S:6!sI/7!sI3tO2S:8!sI/9!sI3wO2S::Q2yO3S:;!tU3WO2S:<!vq+S:=!sH3[O2S:>Q!&4j&S:?!#420QQ1Bfb!#424S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:!vM$If0Q6MQ9~Q:HQ!$R;-@!$R;$:J!vn0KQ2KQ!&ev1@!$Q{$:L!$Q{$:M!sD3xO2S:N!&]L$:O!vG32O2S:P!&]L$:Q!sD37O2S:R!&]L$:!tF32=O2S:T!&]L$:U!sD3!uu$V!&]L$:W!sA0!u|$X!&]L$:YO2S:ZO2S:!w;$\O2S:]O2S:!uw$_O2S:`!~J&1Bf`!v7&a!s6$AQ1<f0!vB-!~/%S:bfXQ:Jf8Q1^!%kR$Q30Q1^Q34!|<&6Q6MQ3SQ:_!t&0cO2S:c!t&0i!s|,dfWQ3Rf8Q1c!s|-c!s|2:MQ:^!s|0!wg$e!s|0u!s|,ffVQ:Lf8Q1m!s|-m!s|3OQ:]!s|0!xG$g!s|0}!s|,hfUQ:Nf8Q1x!s|-x!s|3QQ:\!s|/!y#%i!s|/24!s|,jfTQ:Pf8Q22!s|,22!s|3SQ:[!s|0!y_$k!s|09!s|,lfSQ:Rf8Q27!s|-7!s|3UQ:Z!s|0!z?$m!s|0?!s|,nfRQ:Tf8Q2=!s|-=!s|3WQ:Y!s|0!zw$o!s|0D!s|,pfQQ:Vf8Q2B!s|-B!s|/!ss/!{Q$q!ss0I!ss,rfPQ:Xf8Q2F!ss-F!ss-!$Yi39~e!u,$1Q:Gg0254S:sQ1<Q:0!#>=+`!#>=-:tg025RS:uQ8iQ2m!s~$1!#6<&f<Q2mO1S:vQ4h!tu$!#6T%2S:wO6Q:1!uE'!s>%!z,0!#7#&!uE'xQ:wQ!&q]$!{Y$yf0O6i2n1ApB212nS:z!u2$3Q:FQ!u,&2!u,&:tQ!tp%1H!tp+!~4%f<Q1HO1S:{!tq+!~M&2S:|O6Q:3!tr+!s?%Q:bQ:|!tX%1HO2f0O6S:}!tS'~!tS$5Q:E!tS'4!tS4O!vE41OO1Q!v2%5!v22!uo-1O!t=%!t:%!t7$7Q:D!t7'6!t732r!wV5rO1S;0!t:&7!t:=2r!uQ&;!$w#$nS;2!t@$9Q:C!t@'8!t@4t!t@5tO1S;3!t@&9!t@>tO2S;4!uW,S;5!t@$;Q:B!t@':!t@4w!t@,2xO1S;6f<Q2wO1S;7!xB&;6O2S;8O!#<P&::Q;6O3S;!t\';6!z9/2y!z4'!#EK-;6Q2y!#EK&x!#EK1;6!#EK'2y!#EK/!uR&w!vl':!uR';!uR$=Q:A!#6w/WO2S;<!{p1!#C8$!{o&;=fZQ:<f8Q1W!#6{,W!#4%2?Q:@!t$0[O2S;>!t$2^!t$/?fYQ:>f8Q1[!t$-[!t$/2}Q36f:f1g026\S;@f1Q34Q34Q58f0O5O2i2o2Hr!sy$o!s+$0O!$f\5O4!#Ow%9|O2S;Aei2p3Hms!v<$!&#q$Yi2q4__rc!s4$q!sr$pi2r4Hinv!s4$r!$q\BS;Bi2s3Hf!t^%s!sVCi2t2H!'G>$t!$r`G1!$r`612m000i2u1!$}K$ui2v5Hacc!uT%vi2w4Hac!uN%wi2x4Hsok!s4$xi2y3Hfb!s3$yi2z3Hv!s3%zi2{5Hpin!sk%{i2|4Hsc!$so$|i2}3Hs!sx%}!th$!#I$$!xI%!#KQ$5!s+$!$wj%!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$!$tr5!s+$!$te-!$t_%O1i2~>!$ta/!t0%~Q!$t`2D!'A{P6IQ6HQ6LQ6KQ6MQ!$qE$!$q,$!$pmL!$pU-!$e#%WQ1!'aB';CO1O3S;D!$[M$;EO2S;FO2S;GO2S;HO2S;IO2S;JO2S;KO2S;LO2S;M!$pK,;M!$pK';L!$pK';K!$pK';J!$pK';I!$pK';H!$pK';G!$pK';F!$pK';E!$pK$!tk$!$pK&;N!|k9KQ!$lg$!$l?$!$k_$!$k4$!$j^$!$j3$!$i`$!$i=$!$hj$!$h?=;CO1S;OO!$h?,;P!~x&!s$0S;QeQ;QeQ!$h:+Q7XQ!$gg+!$gV'!$gE'!$g4'!$f{'!$fj'!$fY'!$fH'!$f7'!$e~6;OO4Q7dO3S;R!#{67;SO3S;TeQ;TQ!$9o$!$9F$!$8c$!$5{$!$5h&Q8R!#y~;UQ2dQ;SQ8AQ!$5A&;UO7S;V!$5A$;WdQ;WQ!$5<>!sd&!$5<<Q!#|P3!#{m&Q!#{h<;U!#{h5Q!#wy890f1Q;V!#wK4Q!#w+5Q95Q96Q;SQ!#vu3;XQ!#va1!#u/>!#tj&;XQ!#tV1!#sH/!#q8-K!sY,!#ps1!#oy,N!s~-!#oB09QO2Q!#k|$V!sK-!#kK0!#jA,;XQ!#j#19]Q!#fN&;XQ!#f:1;!#5e$s!#9'G!#9Qc!#9L$!#9C$!#9;$!#93$!#9+$!#8}$!#8t$!#8l$!#8e~!#8eM30!#8e0!t6$30!#8e3A!#8e~!#8eO!'s9';Y!#8e$Z!#5M%[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;c!#8e-c!#8e+b!#8e+a!#8e+`!#8e+_!#8e+^!#8e+]!#8e+\!#8e+[!#8e%Z!#8e-d!#8e~!#8e0YO1S;e!#8e/f!#8e8geQ;g!#8e~!#8e=e!#8e'!$?C7S;iO3S;jeQ;j!#8eei!#8e/kO7S;l!#8e%mdQ;m!#8e@i!#8ewk!#8eRl!#8ePi!#8e5n!#8eWn!#8eTn!#8eFn!#8eFn!#8e>n!#8e>n!#8e~!#8e~!#8e~!#8eD1!#8e0!t<$31!#8e3>!#8e~!#8eO3O1!#8]$o!#5E%pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;vO2S;wO2S;x!#8]-x!#8]+w!#8]+v!#8]+u!#8]+t!#8]+s!#8]+r!#8]+q!#8]+p!#8]%o!#8]-y!#8]~!#8]/!v?+S;z!#8b/{!#8b8|eQ;|!#8b~!#8b=z!#8b'}!#8b8~O3S<0eQ<0!#8be~!#8b-<1O7S<2!#8b$<3dQ<3!#8b@~!#8bv<1!#8bQ<2!#8bP~!#8b4<4!#8bV<4!#8bS<4!#8bE<4!#8bE<4!#8b=<4!#8b=<4!#8b~!#8b~!#8b~!#8bD2!#8b0!tB$32!#8b3<!#8b~!#8bK!#~h%<5!#5@$<6O2S<7O2S<8O2S<9O2S<:O2S<;O2S<<O2S<=O2S<>!#8],<>!#8]'<=!#8]'<<!#8]'<;!#8]'<:!#8]'<9!#8]'<8!#8]'<7!#8]'<6!#8]$!tk$!#8]&<?!#8]~!#8]/!#rN$O1S<@!#8X&<A!#8X7<BeQ<B!#8X~!#8X<!tw'!#8]%<C!#8]7<DO3S<EeQ<E!#8]d<D!#8]/FO7S<G!#8]%HdQ<H!#8]?!sd&!#8]>[Q!$j19!$j%4!$iy'!$iq'!$ii'!$ia'!$iYcO!so'!$iL&!$iD'!$i<'!$i4F!$i++OQ!$gNS<IQ!$9V%Q8kQ!$]P,!$]@,8oO9S<JQ!$]03!$\s3<!%[T-<K!#rr$!#<^@!%\~+8Q<K!#<^EG!#<^61Q8~Q92Q<JO1S<Lf0!%jo%!#<p5<D!#<p$<L!#<p,M!#<p2!$C]'LQ8~Q<J!$<e1!$W]7Q9<!tO&N!$=W&8~fLQ9?!s=&O!$Dj,!#=w<1Q9BQ!u:0<MQ!$V|?!tm5!$Vh7!te,9BfMQ!t]:!t[1!$V/,!+0[:3LQ!$UI:!$UF-9J!uK4!$U3?!uK4!$U38!uK-JfO!uK5!tL'MQ<Lf1!vq0!$T[>!vq5!$TG7!tL-MfP!tL3!vi1R!viIS!vi<91Q9UQ<Lf3!u=0!$RV;9X!vc6!$RF7!u=-XfS!u=5!t:+!$R%;9[!vQ6!$Q]7!t:-[fT!t:1!vO1^!vOI`!vO<!u'&!$O|;9c!v?6!$Ol7!u'-cfW!u'3!$Oi+9e!u}6!$OB7!sx-efX!sx/!u{1i!u{Ij!yL=!$MZ%9l!ti6!$M349o!ti/of[!ti0!$JX$9uQ9vQ9xQ9yQ!$Gj:!t{?!$G18<P!$G1$!$Fd$!$FT-:0!%kx$<QQ2KQ!$F#$!$Eb$!$EE-:8!sL&RQ:CO2S<SO2S<TO2S<UO2S<VO2S<W!v2$!$CL$<WQ6MQ:KQ!$@A':aQ!$?s<!+KP4!#<1%X!u?&!$@43:cQ!$?l;!s\1!$?l-:eQ!$?L;!s\2!$?L,:gQ!$?+;!s\2!$?+,:iQ!$>d;!s\2!$>d,:kQ!$>D;!s\2!$>D,:mQ!$=|;!s\2!$=|,:oQ!$=\;!s\-!sS&qQ!$=<;!sS,!#I]39~eS<YQ6MQ<QQ<VQ!$=:1!$5q$<I!$<}+3IQ!$<q'3IO2S<ZO6Q<Q!tU&3IQ!$2s,3!$?%+<[Q<ZQ!$<X$pB!$9j'3Q<U!$<P8<I!$<P4Q:{Q!$<8&!$;m&!sm$5Q<T!$4O/OO2Q:xf[Q:4f8Q1O!y'-O!v--S<\!sf$7Q<S!$;A8<I!$;A3Q!$;:,!$:p&!v`$R!$:m;<I!$:m+3IQ;3Q!vU%R!vU,!v?%!$:R-Q!$:O@<I!$:O+;6Q;7Q;8O6Q;9Q!$8g&Q!$8d1;<Q!$8@;!zE2!$8@,;>Q!$7t;!s\-!$7t'Q;@f1Q<X!$7o-!xs$!$7i,S<]!#Q&6_Q1=Q<P!&3h&!$7b%!s+$!$7Z%!s+$r!#XXG!#YL~!#YL~!#YL~!#YL,3!#YL0!tH$33Q!#YL11U!#YL~!#YLH!#:y$^!#V/%_O2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<g!#YG-g!#YG+f!#YG+e!#YG+d!#YG+c!#YG+b!#YG+a!#YG+`!#YG+_!#YG%^!#YG-h!{A5!#YGm7P!#Y2'i!}3&!s$0S<jeQ<j!#Y2~!#Y2=!$6/'<k!#S{8lO3S<meQ<m!#Y,el!#Y,/nO7S<o!#Y,%pdQ<p!#Y,@l!#jdwn!#jdRo!#jdO<l!#jd5q!#jdWq!#jdTq!#jdFq!#jdFq!#jd>q!#jd>q!#jd~!#jd~!#jd~!#jdD4!#8>0!tN$34!#8>/1L!&=PR!#8>h!#52%TQ!#j^,rQ6ZO2S<sO2S<tO2S<uO2S<vO2S<wO2S<xO2S<yO2S<z!#88-z!#88+y!#88+x!#88+w!#88+v!#88+u!#88+t!#88+s!#88$!t[$fBQ!&8k<!#8$X!un+<@O3S<{Q!&0B9<|eQ<!#{^~!#{^%!&-:-!#i{&S<}Q!&,s9<~O3S=0eQ=!#{Xe<!#{X/=1O7S=!#{X%=3dQ=!#{X@<!#{Xw=!#{XR=!#{XP<!#{X5=!#{XW=!#{XT=!#{XF=!#{XF=!#{X>=!#{X>=!#{X~!#{X~!#{X~!#{XE5!#7r0!tT$35!#7r3!$Xb~!$Xb:<rQ;EO2S=5O2S=6O2S=7O2S=8O2S=9O2S=:O2S=;O2S=<!#7_,=<!#7_'=;!#7_'=:!#7_'=9!#7_'=8!#7_'=7!#7_'=6!#7_'=5!#7_';EfBQ!$X#r<{Q!$WT9==eQ==!#7Q~!s/$<}Q!$W89=>O3S=?eQ=?!#7;d=>!#7;/@O7S=A!#7;%BdQ=B!#7;?!sd&!#7;r@!#7;RA!#7;O=>!#7;5C!#7;WC!#7;TC!#7;FC!#7;FC!#7;>C!#7;>C!#7;~!#7;~!#7;~!#7;D6!#7;0!tZ$36!#7;3A!#7;~!#7;=[O2S=DO2S=EO2S=FO2S=GO2S=HO2S=IO2S=JO2S=K!#7;-K!#7;+J!#7;+I!#7;+H!#7;+G!#7;+F!#7;+E!#7;+D!#7;+[fBQ!$VUr<{Q!$V&9=LeQ=L!#7;~!#7;'!$Uf8=MO3S=NeQ=N!#7;eM!#7;/OO7S=P!#7;%QdQ=Q!#7;@M!#7;wO!#7;RP!#7;PM!#7;5R!#7;WR!#7;TR!#7;FR!#7;FR!#7;>R!#7;>R!#7;~!#7;~!#7;~!#7;D7!#7;01pB0137!#7;3>!#7;~!#7;=pO2S=SO2S=TO2S=UO2S=VO2S=WO2S=XO2S=YO2S=Z!#7;-Z!#7;+Y!#7;+X!#7;+W!#7;+V!#7;+U!#7;+T!#7;+S!#7;+pfBQ!$U3r<{Q!$T[9=[eQ=[!#7;~!#7;'!$T?8=\O3S=]eQ=]!#7;e\!#7;/^O7S=_!#7;%`dQ=`!#7;@\!#7;w^!#7;R_!#7;P\!#7;5a!#7;Wa!#7;Ta!#7;Fa!#7;Fa!#7;>a!#7;>a!#7;~!#7;~!#7;~!#7;D8!#7;0!ud$38!#7;3<!#7;~!#7;<<6O2S=bO2S=cO2S=dO2S=eO2S=fO2S=gO2S=hO2S=i!#7;-i!#7;+h!#7;+g!#7;+f!#7;+e!#7;+d!#7;+c!#7;+b!#7;'<6fBQ!$Sir<{Q!$S>9=jeQ=j!#7;~!#7;&!$Ru9=kO3S=leQ=l!#7;ek!#7;/mO7S=n!#7;%odQ=o!#7;@k!#7;wm!#7;Rn!#7;Pk!#7;5p!#7;Wp!#7;Tp!#7;Fp!#7;Fp!#7;>p!#7;>p!#7;2!%n%%fQ9hQ!%j:$mQ9p!$Bo;!%b6&9}Q!%]N0!$;-$:1Q:GQ!%OG/!%M~,!$8^':DQ!%Kk-!%J]-;;Q!$4m7;A!$4e~!$4e~!$4e~!$4eq9=!#9r/pB0139!#9q2!$4d~!$4d;<rQ<_O2S=qO2S=rO2S=sO2S=tO2S=uO2S=vO2S=wO2S=!$xK-=!$xK+=!$xK+=!$xK+=!$xK+=!$xK+=!$xK+=!$xK+=q!#9q+_fBQ!$4;r<{Q!$3}9=yeQ=y!#9q~!#9q'!$3a8=zO3S={eQ={!#9qez!#9q/|O7S=}!#9q%~dQ=~!#9q@z!#9qw|!#9qR}!#9qPz!#9q4>0!#9qV>0!#9qS>0!#9qE>0!#9qE>0!#9q=>0!#9q=>0!#J-~!#J-~!#J-~!#J-Bo").
Qed.

(** * The loop head, +0x174 -> +0x708 (out) | _tr_stored_block's entry, in the code's terms (both): no store; `last`
    in s6, the out flag s11 = 1, len in s5, left in s7 *)
Hypothesis HPBS : 5 <= ds_pending_buf_size ds < 2 ^ 31.

Local Abbreviation lhA := (DStA6a_2.lhA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation b2aA := (DStA6a_2.b2aA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation b2bA := (DStA6a_2.b2bA ROM mem S p zp ds flush ra sp RNG HA HF HPBS).

Definition ai_of (X : deflate_state) : Z := cs_avail_in (ds_strm X).
Definition head14_stop (X : deflate_state) : bool :=
  (cs_avail_out (ds_strm X) <? hdrb X) || DStA6a_2.brk_c ds flush (slen X) (sleft X) (ai_of X).
Definition head14_last (X : deflate_state) : Z := lastA (DStA6a_2.all_c (slen X) (sleft X) (ai_of X)).
Definition head14_pc (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if head14_stop X then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708)) : word) else ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block) : word).
Definition HCLOB : list reg := [1; 10; 11; 12; 13; 14; 15; 16; 17; 21; 22; 23; 27]%bv.

Lemma head14A : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X <= 16 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (head14_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
    /\ (head14_stop X = false ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (head14_last X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (head14_last X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x2c4)) : word)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.slen X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.sleft X))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r HCLOB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH HPBS.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros regs m1 m X HDI HAF HSPL HRG Hbv Hao Hai Hbs Hss.
  pose proof (hdrb_range X Hbv) as Hh.
  destruct (lhA regs m1 m X HDI HAF HSPL HRG Hbv Hao) as (R1 & Hms1 & HRG1 & A27 & A11 & A13 & A14 & Hfr1).
  unfold DStA6a_2.lhA_pc in Hms1. unfold head14_pc, head14_stop.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (hdrb X)) as [T0|T0]; cbn [orb].
  - exists R1. split; [exact Hms1|]. split; [exact HRG1|]. split; [exact A27|].
    split; [intros Hc; discriminate Hc|].
    intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
  - assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
    pose proof (slen_range X Hsl ltac:(lia) ltac:(lia)) as (Rs0 & _).
    pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
    assert (Hsln : 0 <= slen X < 65536) by (unfold MAX_STORED in Rs1; lia).
    destruct (b2aA R1 m1 m X HDI HAF HSPL HRG1 A27 A11 A13 A14 Hbs Hss Hai ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HRG2 & B27 & B11 & B21 & B23 & B12 & B17 & Hfr2).
    assert (E23 : DStA6a_2.b2_l X = sleft X) by reflexivity. rewrite E23 in B23, B12.
    destruct (b2bA R2 m1 m X (slen X) (sleft X) HDI HAF HSPL HRG2 B27 B11 B21 B23 B12 B17 Hsln
                ltac:(unfold sleft; lia) Hai)
      as (R3 & Hms3 & HRG3 & C27 & C21 & C23 & C10 & C11 & Hfr3).
    unfold DStA6a_2.b2bA_pc in Hms3. fold (ai_of X) in Hms3, C10.
    destruct (DStA6a_2.brk_c ds flush (slen X) (sleft X) (ai_of X)) eqn:EB.
    + exists R3. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
      split; [exact HRG3|]. split; [exact C27|]. split; [intros Hc; discriminate Hc|].
      intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (b2eA R3 m (DStA6a_2.all_c (slen X) (sleft X) (ai_of X)) (slen X) (sleft X) HRG3 C10 C11 C21 C23)
        as (R4 & Hms4 & HRG4 & D22 & D10 & D11 & D12 & D13 & D1 & D21 & D23 & Hfr4).
      exists R4. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
        eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HRG4|]. split; [rewrite (Hfr4 27%bv eq_refl); exact C27|].
      split.
      { intros _. unfold head14_last. repeat (split; [assumption|]). exact D23. }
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
Proof using HPBS HWF.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF). unfold MIN. rewrite wrap32_mod.
  destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds)), (Z.ltb_spec (ds_w_size ds) (ds_pending_buf_size ds - 5));
    rewrite Z.mod_small by lia; lia.
Qed.

Definition hbrkA (X : deflate_state) : bool := if flush =? 4 then sbrkB MINBM X else sbrk flush MINBM X.
Definition hlastA (X : deflate_state) : Z := if flush =? 4 then slast X else 0.
Definition hstopA (X : deflate_state) : bool := (cs_avail_out (ds_strm X) <? hdrb X) || hbrkA X.
Definition head_pc (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if hstopA X then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708)) : word) else ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block) : word).

Lemma hbrkA_14 : forall X, hbrkA X = DStA6a_2.brk_c ds flush (slen X) (sleft X) (ai_of X).
Proof using HPBS HWF.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros X. unfold hbrkA, DStA6a_2.brk_c, DStA6a_2.all_c, ai_of, sbrkB, sbrk, sall, Z_FINISH, Z_NO_FLUSH.
  rewrite MINBA_M.
  destruct (Z.eqb_spec flush 4) as [F4|F4]; [rewrite F4 | idtac];
    destruct (slen X <? MINBM), (sleft X <=? slen X), (slen X - sleft X =? cs_avail_in (ds_strm X)), (slen X =? 0);
    cbn; try reflexivity; destruct (flush =? 0); reflexivity.
Qed.

Lemma hlastA_14 : forall X, hlastA X = head14_last X.
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros X. unfold hlastA, head14_last, lastA, DStA6a_2.all_c, ai_of, slast, sall.
  destruct (flush =? 4); reflexivity.
Qed.

Lemma hstopA_14 : forall X, hstopA X = head14_stop X.
Proof using HPBS HWF. intros X. unfold hstopA, head14_stop. rewrite hbrkA_14. reflexivity. Qed.

Lemma head_pc_14 : forall X, head_pc X = head14_pc X.
Proof using HPBS HWF. intros X. unfold head_pc, head14_pc. rewrite hstopA_14. reflexivity. Qed.

Lemma headA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X <= 16 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (head_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
    /\ (hstopA X = false ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hlastA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hlastA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x2c4)) : word)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.slen X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.sleft X))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r HCLOB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HPBS HWF.   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros regs m1 m X. rewrite (head_pc_14 X), (hstopA_14 X), (hlastA_14 X). exact (head14A regs m1 m X).
Qed.

End Walk.
End FXG.
