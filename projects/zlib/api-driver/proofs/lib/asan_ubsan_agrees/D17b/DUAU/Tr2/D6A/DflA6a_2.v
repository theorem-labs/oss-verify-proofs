(*                                FILE > 120 s HELPER SPLIT (                  , option B): fa_blkA keeps its statement;
   statuses 42 / 57 / 69 / 73 come from D6A/DflA6a_2h.fa_blkA_h (the same walks word for word), the other four stay
   here. Every name / statement / body unchanged (kernel compare vs f0133372). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                RETARGET (   ,           ,            ): FRi and FRis carried the 11-15 image range and image-shadow
   literals; on AU they state the placed AU DeflKitF6a's forms (DKF / dkf_open / dkf_imgsh,     ), as DflA6a_1          
   DATA CHECK: no literal here comes from image contents. decscan (          , image upper bounds included) finds no other
   decimal inside either image or its shadow; the hex literals are offsets added to the deflate function (dis-compared
   EQUAL Both vs AU,                                   ); the rest are sizes (frames, stack windows, the configuration
   table's 160 bytes), deflate_state / z_stream offsets, C constants, the shadow base and bit bounds. 0 replay lines. *)
(*                (   , decscan r17, this text only; DONOR:       D17b/Both/D6A/DflA6a_2.v         , replay-refused in      ,
       ): the 11-15 decimals of deflate's .got slot (its datum the shadow-base variable), of that variable and of the status
   mask's .rodata cell are now the AU names, as the placed ASan twin writes them: AddrAU.a_deflate_1,
   AddrAU.d___asan_shadow_memory_dynamic_address, AddrAU.a_deflate_2 (mask_cellA's statement; its value 72127979962044417 is
   the AU datum at a_deflate_2, AddrAU's datum comment, and mask_cellA's vm_compute proof reads the AU image's bytes). *)
(* b4 (seat of             ): deflate() on the both image, the front's block FA (entry -> the flush test at f + 0x134), made by                          from the ASan text and the runs' files of                   What the both code changes (both-patched.dis l.99523-     , l.99673-     ): the frame 256; the shadow base's cells; the flush test's point; the status bitmask's address (deflate's second pc-relative target, AU: AddrAU.a_deflate_2;                 absolute address dropped); the registers at the flush test (x21, x15, x13) and FA's write set. The other comments are the ASan text's. *)
(* reloc14 d8b980fb15cff73697fd6766de908669 *)
(*                    (ASan deflate() G0, footprint form): deflate()'s front, block FA: the prologue and deflateStateCheck (+0x0 -> +0x11c, the flush test), at every status the check passes, with strm, zalloc, zfree and the state pointer as the call has them (U: Defl6u_1.pro_a / DeflEarly6u.pro_e). Kit: DflA6a_1's (               ). *)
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
Ltac2 kr_t_DflA6a_2 () := KReplay.lz_vm "#$0[I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z!sD/!tt24list00C<!trZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!uL25Logic3and00C9!tGZ2E17BitsLib2BR!u6n6Segs6a8s6a_segs!z_>Z!z:I1!w|yFdC56Stdlib6ZArith6BinInt1Z3mulC!{5x>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!}b82eq00!wZ~_!yb$!t-x<ds_hash!t1%!|?;2l!sB=3sub!sC=ad!}==6of_natC!#9q;lengthC8!uoZ7CatExec6wbytes!#6J^:SymEx2Expr2zw!~5x8dsh_roml!#9coKBase6a;rom_local6a!u~_6MemRel5cell!vo`8DSLayout8p!#3z%K!xu;3nat!#9@-!sE71!|+l6ZIface7arr_len!s~xget!vZh6p!#6N$!srjhead!sr`Z!sr&;zsl_scalars!tkkstrm!tkh9zsl_input!|wn<DeflBlkApi6a:zsl_outA6a!#30w6RZmisc!t&x3CST!v6{5rod!#4,g9!s7$_o!x1p!uz-GDo!ttf6mappedC!#IT7notK!#N1B2!#4'r3arr!#?,x8cs!|b&!t,x:cs_out_!#Dk{<cs_avai!}n$!#LA?!#Ktx<region_facts!#B+<pow!#C&=!#9Kh=p_pending_buf!#6qg6zp!}c$!srg5zp_in!wKn:!wK&A6a6dka_frK!#T>;!xky;BR_st_fram!#H534Znat5Nat2Z9is_nonneg!xr<>pow_po!sN'!#Ks74True00!sj<:pow!sf&K!#Ye@2I4!sj&9micromega:ZM!s1';!t#%!vD$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@!vP7!sD,!vB75Tauto8GFormula08I!uiC7!sQ'0C!su;5eKind!#_3<uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#Jl<!ur%!t[F4!t[I3!wK<8B!uq&C!zZ@CZ!sT$Checker_soundK!#W':1!xB=bool!#gu-!sF81!tZA=!tZ0C!{2<4find!vaE3!#SNxapart_ij!tn6;ZifyClasses;rew_iff_rev!#C&2Peano2lt!siB5mkrelI!#QP?0!#7x=6inj_lt!#39?1!#W]_FillWinMem5!v5$!u_,5Lists7ListDef3nth!yR=pro!#hZ^3D6S@!#J#,_free:zr_!#A'$sK!tGA1!#HZeAcells_write_other!#4lE5!sJF3!{ME!#4>E7!#3SH!#6qF6!#c$8or!#7w7!#;t75!sOK7!#CXgA!#V+,!#A;%!s}g8zsl_SIZE!#N?78eq_ind_r!sD86!sD%!#c@<to_na!#L[y9!#L[$p!#GWaTreesRodBtrees_rod_clear_wr!#Gdn!t5'6a3R!#U3`7RomRead<wr_ok_!#f3d!sw':!sw%reflC!#|`?;bv_unsigned!#I`xrom!sM%!#XVg@!s7$_out!vLf!sz&>!sz,!vO$!ttfsub_franges_here!szf:in!sy'!#]Dz7zrh_img!#6rE2!#6r75False!#;~a3DS68ds6!#4x$!#<po3ZRFC>!v[l8DflA6a_23FXG4Walk=!zS%!#n6$D!xdf=!#_8$!{S'!#rv[StoreOk<!tn&grows".
(*                    (           step 1, proof only): file 159.8 -> 113.1 s user (      dc3 over     ) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_2h.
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
  ltac2:(KReplay.run1z (kr_t_DflA6a_2 ()) [] "#'g>p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004CS1=g004aS1>Q1:O1g005AS1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006YS1@f4f3f2O<g0087S1Ag008RS1Bg009YS1Cg00;4S1DQ!uQ7;RS1E!s7'E!s%7!sA+!ux&FO1!s$3S1G!s;7HQ!tC7!su'GO1S1I!s\5J!s\:EQ!sT7Kg00<7!vD>O6S1L!vj1g00=OS1Mg00=lS1N!sW$O1!tF$!xN$OO2S1Pf4f3O;Q!vo$?QS1Q!w^JQ1@f5f4g00@iS1Rf3!xH$BIS1S!s2&CgS1T!s2&EES1Uf3O1O?!t9%FcS1VQ!y1$G=S1Wf3O1Q1W!ts&O3Q1AQ!sG'H]S1X!sG%X!sG-VQ1=Q1N!s?%!uU'O3O2O2O2g00J@S1Yg00J\S1Z!u-$Q1@O2S1[f3O2Q!sB$K9S1\!u<$KVS1]g00L6S1^Q1:f3O2O1O2!s_$O2Q!zoLQ1@g00LVS1_f8g00M^S1`f5O1f4O3Q1_f7Q!s6,f6O<!|E%!s+%f0Q1BQ1CQ1HQ1JQ1KQ!xE3Q1Pf6f5!wy$Q!wtP8f7Q1Rf6O1Q1S!s,%T!s,%Uf6!w`&!vt'W!s?%!wV6Q1X!sB%!wQ76!wQ7!twT9f8Q1Rf7!tw%!s,$T!s,%Uf7!tw47!tw>7!tw;7!tw5Q1YQ1[f7!s0&\f8Q1]Q!xz%7!xz]Q1_f<Q1`f9O1f8!xp%;!s6-f:!xp5!vKO;f:Q1Rf9!vK%!s,$T!s,%Uf9!vK4:!vK>:!vK;:!vK<:!vK+;!vK,:!vK0g00Nh!uFC5flushp,2ra!uS/p,2HHO<g00PF!si%O1f4!v>Q@f?Q1Rf>!v>%!s,$T!s,%Uf>!#4>+QfS1aQ1Cf@g00RoS1bp,1pO!#6,$!#4r$T=S1cg00T\S1d!s8$U;S1e!vC$Rf?O1!uc$VSS1f!s:/O7!w+$!t'+WkS1g!t'-2!#9j'hQ1c!s%$d!s6%iQ!t+&S!sp%Q!t#&S!t#9Y7S1j!t#'hQ!se,T!se1T!se-g00ZCS1k!sj'[TS1l!sj%!vn&1SQ1U!sX$6!sV%\`S1m!sV$!sH$!sD'4!sD%]oS1n!sA23!sA%_RS1o!x$NAf@!sh'<g00`nS!sQ$ds!vy&!v#&!uG&!sQ'5!#3{$!#4%&!}`RBQ1`f?O1f>!}`%A!s6-f@O<f0!w7&BQ!y83!x$'!w<'RfA!w</!s5&!w{/CQ!xw,!wv/SfB!x]1B!s`6!xX:!s`0T!s`0k!s`&!xN7B!xN&Q!xI%C!x-+B!xI&Q1n!s<2!#3C$!x?ODfC!sc'<Q!x:-B!x:%!s,$!u%$!sL'!x:2!ut'D!vV<C!vV1C!vV3D!vV<!s`0T!s`0k!s`&!vV7C!vV1D!v@+C!vV-!s<1!vVUEfD!sc'!vV0C!vV%!s,$!u%$!sL'5!{h^FQ1`fCO1fB!{h%E!s6-fD!{h-F!wL<E!wL1E!wL3G!wL<F!wL1F!wL3G!wL9F!wL1G!w6+F!wL-!s<1!wLUHfG!sc'!wL0F!wL%!s,$!u%$!sL'5!zz7H!ur<G!ur1G!ur3H!ur9G!ur1H!u\+G!ur-!s<1!urUIfH!sc'!ur0G!ur%!s,$!u%$!sL'5!z>\JQ1`fGO1fF!z>%I!s6-fH!z>-J!vh<I!vh1I!vh3K!vh9J!vh1K!vR+J!vh-!s<1!vhULfK!sc'!vh0J!vh%!s,$T!s,%!sL%5!yZ0!u6$L!u69K!u61L!tx+K!u6-!s<1!u6UMfL!sc'!u60K!u6%!s,$T!s,%!sL%5!xvZNQ1`fKO1fJ!xv%M!s6-fL!xv%!v+$N!v+9M!v+1O!un+N!v+-!s<1!v+UPfO!sc'!v+0N!v+%!s,$T!s,%!sL%5!x:-!tf$P!tP+O!tf-!s<1!tfUQfP!sc'!tf0O!tf%!s,$T!s,%!sL%5!wjXRQ1`fOO1fN!wj%Q!s6-fP!wj%!u\$R!uF+Q!u\-S!s<+R!u\XTfS!sc'!u\0R!u\%!s,$T!s,%!sL%5!wB+nfT!tK+S!tKXUfT!sc'!tK0S!tK%!s,$T!s,%!sL%5!w#VVQ1`fSO1fR!w#%U!s6-fT!w#%nfV!uA+U!uAXXfWQ1UfV!uA3V!uA%!s,$T!s,%!sL%5!vd&!t3OYfXQ1UfW!t33W!t3%!s,$T!s,%!sL%5!vLTZQ1`fWO1fV!vL%Y!s6-fX!vL%!u%O[fZQ1UfY!u%%Ag00bGS1qf[O1Q1A!so%!s3&g00ceS1rg00e2S1s!t{CUfZO1O8f\f[O!#M5%fKS1tf[Q!#]B%p,1KO2S1u!s/$3Q19g00gUS1vQ1VQ1;!u8%f0O1g00gnS1wQ!#e]$xO3O1S1yQ!sP'f]f1O1Q!s?%!#Vc$i201xpB1120!#4?&!wX,!uH$S!s,%T!s,%Uf[!wXX^Q1`f[O1fZ!wX%]!s6-f\!#XG&f0Q1qf]!vt/^!s3$Q1rQ!vjG]!vj$_f^!{c&tf^Q!vW-Q!v'/`!v'4!u~1!tP'_!tPP^!tP$`f_!tP+_!tP<a!tP>!wN/!tP$S!s,%T!s,%Uf_!wNXbQ1`f_O1!v@%_fa!s6-f`!wN,!ur&a!urPa!ur$cfb!ur+b!ur<d!ur@!tALb!tA$dfc!tA+c!tA<e!tA<!w3/c!w3%!s,$T!s,%Ufc!w3XfQ1`fcO1!v/%_fe!s6-fd!{[/!ucId!uc$ffe!uc+f!uc<h!uc>!sa$g!sa<i!sa:!vD/g!vD%!s,$T!s,%Ufg!vDXjQ1`fgO1ff!vD%i!s6-fh!vD/tfi!u'<l!u'Fj!u'%!s,$T!s,%UfjO1O5f!sN0k!sN%!s,$T!s,%Ufk!uS%!#dU'!#Zz&l!#K&$MQ1h!#e#,2S1z!wl&!sU/S!sU'!#eP7!#K}&!sJ&X!sJ2g00hPS1{g00idS1|Q1U!sQ$1Q!s2$!sT'1S1}!s}0\!#eh&=g00kCS1~!s`+O2O1S20g00ldS21!s>+S2!}=$!s`,Q!s[$!t1+O2S23O1S24Q!s\$!tJ,25O2S26!tO&Yg00nGS27Q!sw%YQ24Q!#6a&!#J-YoQ1`flO1fk!yF%n!s6-fm!#=s$!wi1n!vn%!wW9o!wWFo!wW9Q1{!wA%!sG$1Q!w><!v\%!sL%!w9%8!vV%!s9%S29O2Q!vS,Q27Q!s9$!vN&8!vN1!u94p!u9Fp!u9Cp!u9Hp!u9,:!u9&!s9$S2;!u95;!u9,:!x_^sQ1`fpO1fo!x_%r!s6-fq!x_5Sfr!v/Fs!v/Cs!v/Hs!v/,<!v/&!{o&=!v/5=!v/,<!x@>Tft!tkCt!tkHt!tk,>!tk&!s9$S2?!tk5?!tk,>!wr\wQ1`ftO1fs!wr%v!s6-fu!wr5Tfv!uaCw!uaHw!ua,@!ua&!s9$S2A!ua5A!ua,@!wL3!tE'x!tEHx!tE,B!tE&!s9$S2C!tE5C!tE,B!v~Z{Q1`fxO1fw!v~%z!s6-fy!v~+!u;'z!u;H{!u;,D!u;&!s9$S2E!u;5E!u;,D!z~4!t%4|!t%,F!t%&!s9$S2G!t%5G!t%,F!v<Wp+01@Q1`f|O1f{!v?%~!s6-f}!z?/!tz4~!tz'!tw&!s6&!tt31Q1U!t8$!sE&!u$%!#;o1!sF,!s&$2!sf6A!sfBA!sf,!v#WDQ1`!sm&!t\%3!s?&C!s?4p+01B!v9%!tq1C!tqBD!tq,g00ne!tsC!#}t@!vB$AQ1Yp,1K!sF$O2S2H!s7$2spg010GS2IQ1hQ1D!$6v3!#|%$2JO1S2K!s2%LO1S2MO2S2NO2S2OO2S2P!t4+Q27p,1S!uU%1\p,1S!$6I3E!s+1!$80'!t;&QO1S2R!u{$!s$32Q2NO2O2S2S!t@%g010dS2TQ27!#y$'O2S2U!tM%!#y<,zO2S2V!sf$S2WO2S2X!u'/!#p|'O2S2Y!sd'g!sd0Z!sd&[O2S2\!sd1j!sd,]!sd'!#j^'!#FE$!#73'2S2^O2S2_!sv&`O2S2a!sv/g011@S2!uG+!sx&!s7'Q1PO2S2c!v++d!t[1l!t[,e!t['!s:&!wS32J!v},S2f!w$&S2gO2S2h!tb22SS2i!z9$!t'%j!tf'!s;'Q26O2S2k!sk&lO2S2m!sh/3_S2n!sh-oQ2T!sh$!s;'!#:a&}O2S2p!t]+qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2y!~s%2PQ2y!~>WI!}}&F!}}%E!~>+H!s?4p+01G!~>$!t<&AQ2SQ2x!tEWM!t+&J!t+%I!tE+L!s?4p+01K!tE%!t<%AQ2XQ2w!tEWQ!t+&N!t+%M!tE+P!s?4p+01O!tE%!t<%AQ2\Q2v!tEWU!t+&R!t+%Q!tE+T!s?4p+01S!tE%!t<%AQ2aQ2u!tEWY!t+&V!t+%U!tE+X!s?4p+01W!tE%!t<%AQ2dQ2t!tEW]!t+&Z!t+%Y!tE+\!s?4p+01[!tE%!t<%AQ2hQ2s!tEWa!t+&^!t+%]!tE+`!s?4p+01_!tE%!t<%AQ2mQ2r!tEWe!t+&b!t+%a!tE+d!s?4p+01c!tE%mQ2rg014j!#;2]AO<Q2T!s3$1KO2g016GS2z!$C7E!tp&h!tp&f!tp%eO3S2{p+01g!$CTS!#6b'7!#6X&|!t3&i!t36}Q2{Q1R!t9%1Q1S!s0+T!s0+U!s0&O?S2~!t\$!#BN$W!sH+!$>u8!sE+!$>x5!sB+!$>{0S30!v]%b!wTX2|p,2HH!vp$!t0$!ue$!uc$p+01ag018CS31!#A,2g!#=x$S32O1S33!#:j&]Q32!s>%4Q!s[&:!v_%2S35O1S36!sQ-!s7$7O2S38Q31Q23O1S39!sG&24O2S3:g018hS3;Q1hQ2MO2S3!yO$27Q1hO2S3=!sU'MO2!s?&2NO2!$D4-S3>!tC'!sY$?g019PS3@g019lS3A!t&%f1O3pB0000i212HapB0121S3BQ3?Q3@!t6'!t'/!sF$C!v7$=Q1=g01:PS3Dg01;0S3Eg01;\S3Fg01<HS3G!sI%=1S3H!sW$iO2S3IQ!s?$Q!s:&!$@@%2S3J!s9'dO2S3KO3S3LO3S3Mg01=ZS3N!xf$>FS3OQ3EO1O3S3PQ1>!s3$g01>fS3Q!tA%?DS3RQ1=f!yG$Sf1Q!s5%3O2S3TO4S3Ug01?bS3VQ1=!sd$@@S3Wg01@dS3X!s;'AOS3Yg01AnS3ZQ3Zg01BNS3[g01BnS3\Q!sQ&Q3YQ!sG$Q!sB$CRS3]!tX%D=S3!y`$2|O2S3_g01D`S3`g01EGS3a!ug$!#E4%2S3bO4g01EjS3cO7S3dQ1wQ3ZO1Q3W!t:7Q!tQ9Q!tL'FJS3e!w3$!t7%!uv$fQ3_O3S3gg01FmS3h!sD'E!tU+iO4Q3cO7!tM,!t6>Q!t1&fQ3bO3S3jQ3hQ!si+S3kO8O8g01GT!sj,[O2S3lg01H6f0f2g01HhS3mg01IBS3ng01IbS3oO2Q1VQ!s6$JBf0f2O2Q3oO3dg01Jn!vu$7f1O3O4S3pi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{]$5i264__x2!s4$6i274__x3!s4$7!{V+!|~$|f!#Fq&Zf1!xE$!$Uh%Q1Zf!s2$f4!}F1!|G$5!s+$6!s+$7f0p+01l!#Lc'f6p+01aO5i287__arith!tt$8i296__sat4!s6$9i2:!s6%5!s6$:i2;5cstr1!s5$;i2<!s5$0!s5$<i2=4cstr!s4$=!tr$u!#4M%eQ33Q34Q36Q38Q39Q3:Q3<Q3>Q3BQ!~B-Q!||&!|w'Q3UQ!|D&!zSZKMS3q!yH0r!yH2s!z6,sO8Q3lQ3!x2%2!x8%!x/%!x#%!ww%!wo3!$Pf$0f!{4$tf!#hW%1\f1f2!ww%S3u!wd>,2sp!#R[&:p+01kO2O1S3v!w~%+01`O!wX%8!w^%!wT%!wK%!wB%!w:%OCQ2zQ2~Q30Q2z!$9t$Q2{!$IwD!#9k&!$Iz+!s8+!$AE,!sq$!$B$8!sg4!s8,O7S3w!sj1!$;T8!sj4T!sj0x!sj$k!sj'!$6H5!sU'6S3y!sS$m!sS%!sJ$!sF-4S3z!sF$n!sC63S3{!sC$!$'FK2|Q!#@F%!sk+<S3|!#rO,!s=&!#@]A5S3}O2S3~O2S40O2S41O2S42O2S43O2g01L0S44!#?p^Q1dQ1ig01MNS45g01N9S46!s<%O2Q3=g01NQS47g01O6S48Q1=Q46Q1]Q2Tg01OUS49Q1dQ27Q3mQ1=Q27O2S4:!x6$h!s:&1hO2S4;O<!~TB!~K2g01P7S4<!~'&!~U'!#8[?^!tR,=Q3`!s7&!tO%>!#9N&!~1:Q3=f0!|eH4Q45!u}$i!$XF&!s%2iO1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4E!#Ax$!#\J+4O1S4FO1S4GO2S4HQ47Q!w71Q49!vv&4;Q4EQ4G!w#&!sX%I!w#SQ!vzP4>!vo,!t?%J!voC4H!voKO@g01PUS4Kg01QbS4Lg01R>!x'$=O2S4MQ1dg01R^!#:U$1S!{2'!{R-O6S4Ng01T7S4O!sa%Q27Q27O4S4PO4S4QQ4LQ4MQ1iQ4NQ4PO4!|V$TWS4RQ1Cp!#KL$!#5tFh!#5t3!s8$p!#IL/VQ!#IB4h!#IB%4SO1S4T!#Ho+!s7%UO2S4V!#IE/gO2S4WO1S4X!sT-W!sl%Y!xUs!|@&D!#Bm&4ZQ3hQ4Z!xZC1Y!vN,!sc'!xl=S4[!xo/S4\Q4TQ4VQ4XQ!uJ7p-0Q!#>M6RQ1=f!tu$]!#>WAg01UlS4^!#>sSQ!#3P%f!ux&g01VPS4_!sX7f3O6S4`!#F:J4=Q3h!t$,S4a!#?WBi2>4__p!#Df$>!v4&1A!#NJ$f0O2!#DN&27!v5%b!#?N3>f0Q2W!{L+fMO3!wl;!wi/!wfAQ!#PB$1DQ17O1S4cO2S4dQ!#P?'4c!#P?+IQ1h!s7$S4e!#PJ14f!#Oe%!#P5$4c!#P5+!#P/%4g!#P//!sh0!sF$h!v3'!#Dn$!#Nb'Q3Q!s7$!s+%Tf2!{}'O4f!|1+O4S4i!#E8B!yZ:!y$:5O6S4j!}&B!#Eh%g01W4S4kQ!#6m%!#M0$4O2S4lO3S4mO3Q3hg01WWS4n!sL&11Q2LO1O3S4o!y_&O7S4p!#N|^Q3bg01X:S4qQ4m!#NNP!#H+&!u=&ZQ3bO3O3S4rQ3hQ!u,,8O3S4s!{a+tO8!#H<N!{g1!s%%Af3!#HJ&!#mo$f!#x}$!#ly%4u!#Z}$f!$5T%f3O2S4vO!s['!s=%!#4j$f!$s2$!z_3!#H}4!|a,U!#\V+!#8x-20!#8x$!|}'OfpO6!}#5i2?!#Mq$!sB%?i2@!s6%7!s6$@!}GS!{l1DQ3EQ3F!#XK/4?O2S4wQ3MO3Q3NO2Q!#X%+4x!|E9!s+%Sf3!|K-!s2/!sU8T!sU;S4y!s5/O4!#OB^Q3_Q3`!#VL,5!#:]$z!z|4!~4P!#7f@zQ!#Wg+5O2S4{!t<'4j!tAE!#W~E4{Q3_!~T$!#8u+!s}+4aO8!|DWS4|!y50!#VW$!|1$}Q1AQ1Yf3!s5%~f4!#V\'3!#\4$50!#R/&27!|P$51!|02!|6>S52f0Q2O!#Vz'p+01mf7fUp+01bO7!|#5!{_5S53!#:'A4dQ4fQ4gQ!#8\CSf1Q4y!z8E!#8B:!#8#B!y1$4FO2S54Q3hQ!#7I,!y4arQ3hQ54!#7AP!#7$$!#6r&!yQX55!#6r6f!#6c&Q3u!#6L&f3!#6?MS56f0Q2H!#XJ4nO2!#l~$ofWp+01c!#6<6!s+$?!s+$!#6$5S57!yGB!uF,!s%-!#648BO2S58!s:1AO2S59!s:1@O2S5:!s:'IQ3JO3S5;O3O3S5<O3S5=!#6t%!t51!t&+4wQ3KO3S5>!#7F45?O3!#7H8RQ1=f4O2S5@f2!sA67O2S5Af7!#7+,5Bf5!#7+-!#7l'!s:&f3!sh06O2S5C!sh/O4S5DO4S5E!#HRDXaS5F!{VV!#?<$!#gu,2RO2S5G!#6|&2Q4FO1O2S5HO3S5IQ5H!#651S5J!#@HP!#B_'!}u$!wQ$LO3S5M!}1$I!#BJ+5N!~&a_Q3`Q5H!tv+O!#CAaQ4qQ5L!#;>I!v1GiQ4lO3S5P!up$G!tw+Q!#;$e5G!#;$+!#e['5R!t$+!yDW4!#fR0!sSA!uL%!y=-S!#5q$S5T!#<MRi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%Ci2D4__x!#6T$DQ!#4-6g01YES5!$6m'Zf5!}2%Vf6O2f0!#g|'!#Fk&4O2O2Q5VO2O2S5W!#=m%!~O$X!#Fx%3!sQ&!sn$Y!#Fx'!t#&Zf8O2S5[!#>/%9!#>/%\!sD%]Q!tZ'f5!#GP-6O2O2!%>{,7f8O2f5O2S5^!#8K3!#>fHA!s+$B!s+$C!s+$Df0!#>r'!#H6-!#8w,lO2O1S5_p+01m!#ZJ/n!#HP06f7fnp+01a!#?[$<!#9F9!#]90@i2E1A!s3$EQ2zQ3wQ43Q!#eUd4?!#b'&dQ4?!#S+'!#aK%!$=N$5`O2S5a!#aH9dQ27Q4:Q4?Q5`!#aH%!sX%b!#aH~!#Xg'^!t?,c!}$+!#[l95a!#e9Q4?Q!#dY&5`!#bV$5d!v#9!uv%5b!#dI%!#d>~!uh$cQ3`Q!#d3D5d!#d3LQ4KQ!#c''4?!#c'+Q!#b~-!#q%<h!#q%3!#bt5R!#ZiB!#gLbhQ!#k2D1Y!u5$h!#a[>!v</S5e!#aXW!#aNC!#IQ;aQ!#`W/!#`&D!#GH&f!#_}+!#M<$!#_}&!#_s6S5gf0Q2[!xD+fI!#_vg!#Lq;!#FS1!$/7%g01Y_S5h!s1%Z!$/1$hO2S5iQ3JO3Q3KO3!#E^5j!w/,!#^vDp!#@fe4l!#LaP!#CZ4!#\|$5k!#Lz/S5l!#\nc!#\N+f3!#\C,4v!#LvOmf0Q2Y!#\:4S!#\:,!yA'Kfl!#L|TQ53Q!#M#g!#Kp'!#Li'!yV$Q5iQ5:O3Q!#L[$!yK'5?O3S5n!yF+!#JKCQ!#G}D!#GPhK!xr+o!t?D!#FpC!#F8a!zU%!#F8+!#Ec+p!#[2WA!#ES$!#EK$!#EC=Q5WQ!#DT+f6O3Q5[Q!#Cz05Y!#Cn%!#C^nS5q!#Ca8!#CO1S!#CO,g!#CO,j!#COT!s-$!#CJ$xQ42!#CJf@!#CJ,@!#CJ+OO2S5r!#C=B@Q1O!$%`&!sX$s!#C=~!#C=0!t?%t!#@RCr!#C=R@!#C='1O!#C=%u!#C=9!uv$5s!#C=~!#C=-t!#C=Iu!#C=Z@!#C=9!$4T<h!$4T3!#C=5NQ!#A9BQ5fQ!#?5$`!t<+fE!#?5~Q!#>?,!#\Z-!#\$&2Q3T!#v^0!#e?y!#Z3$!#e4M!#8:,!#>9XQ!#=@$]!$Oe+!xA/!#=@&!wL'Gfh!#=@~!#=@2!#<V,!#qG5RQ1=!#TO$vf4!#a?-w!#ai'5B!#`o0f1Q5D!x+E!#;99!#_`T4{!#>x$!#_O/!#>M~!#>M'!#qy+!y6+!#<il!#;31X!#;39T!#;3,j!#;3,f!#;3_yQ41!#;3fB!#;3,B!#WW/FO1S5xO2S5y!#;;BBQ5x!#WR&!sX$z!#WR~!#WR1!t?${!#8PCy!#;;RB!#WR+x!#;;%|!#;;9!uv$5z!#;;~!#;;-{!#;;I|!#;;ZB!$;W/[1!#;=+!$H#9h!#r4$!#:~+J!$H[$!s\DO6!#;MKg!sn+f=!#;MI2ee!#;QS!#Vrl`!#5~I!$E~%fO2O3S5}!#;B;!y&@}!#x\1!#X+F!#X%'f1!#hL'2fO2S5~!#xP&!$Qa%!s=$!$6^2!$98,e!wb,?!wb<!#;a<1!$vy/g01\HS60O2S61!tC$eQ5!$cn%!y|$!s7$7!s\%!s7$Q37O2S6!tp%e!#<RP!#Rf'5<!#wi89Q!#w[5O3S63!#AdB!#<k$w!#w74T!#<k[!yhG!#vV,12Q2QO1S64O2S65Q5HO3S66!#vN4!ytG66!#=S~!#=S/!u?%bQ3iO3S67!tL$5!#=a2!t$X!v;$65!#tU+b!#>`3!#U@V}!sr1!sS@!uF%!wA+!#Uj$!#?z\Q!#D]2!#sk,3f!xg$8f4!#sk+5~Q68!$;Q$TQ2|f5!~E+!sT&9!s9+Zf6!$b5$4O2!#V;+4!~l$!sK'5Z!#tZ$!#V<X!#Ax-!#An'l!#A\+!#AZ,9!#3]9!#H41!tt$6!#:,$!tp%62!%'p,O2eO>!sR$!#A~$zQ40!#A~fD!#A~,D!#A~/5O1S6:O2S6;!#A~BDQ6:!#A~%!sX%<!#A~~!#A~0!t?%=!#?;B6;!#A~RD!#A~'6:!#A~$6>!#A~9!uv$6<!#A~~!#A~,6=!#A~H6>!#A~ZD!#A~/]!%@i$}!s+$aQ1C!${1%j!${1%!#A{&O3!%1]-!$Vu6f0O2S6?!#Vc$!s3%@O7i2F1!$v9$Fg01^4!%B#'!#BJ&1S6A!tK+!tH%!t7=6?Q6@O!#3p$Fp+01FQ1}f\O6!se,i!se>2p!#XQ&}O2S6BO7!#Y5+j!s^A6Bp!${Z'f0!$Y+5i!$Y+%6CO1S6DQ!$XV'6C!s>%E!$Y%/hO2S6FO1S6G!sQ-!$3#$6HQ!$V{0Q6DQ6EQ6GQ6H!#Ed>q!u:,f9!#EeI!t%A!#Z47!$X23!$@8,!#UA'6I!#EyZ!$Q\84O6!#<4Ar!|H$!#E{54t!#:eM!#q$-Af2Q2TQ3t!#EP2!$,s,2!$NE4!#9Q0>f0Q2oQ2p!wc-;!$p+;!#Ef<!woB|Q!$F86nf8fVp+01c!$F8H!x}MQ55Q!$AI;o!$AI%20fXp+01d!#]1U!tXA1!#]$3!#Fy95@!$Y?1!$>x9!sS%C!#G>-f6!#GJ-!#GE~!#GE$!$>j+E!$>j&6JO3S6KQ6J!#GBO!$Gn$6K!#GBK!stA_Q3`Q6J!#Ek3T!#]KbQ!x55!#DX-4f5O2S6L!s,%M!#D[&3tQ6L!#D[,6!}P+!sW$!s6+Zf7!#DX$5!#DX0!}t-5O2!sW-\f6f7O2S6N!#Dm^!s+$C!#_m/!|%-mO2O1S6O!}T$!~t17f8p+01b!}f%:!|@:!#_e1i2G2Zi!s4$GQ6A!#;S$m!#=_+!%9j&g!#=_$fO3S6!&/%'!#:$$1O4e!sg$!#ET${Q3~!#ETfC!#ET,C!#ET-2JO1S6QO2S6R!#ETBCQ6Q!#ET&!sX$S!#ET~!#ET1!t?$T!#BiCR!#ETRC!#ET+Q!#ET%U!#ET9!uv$6S!#ET~!#ET-T!#ETIU!#ETZC!#ti8!%PS+!#BZ24U!v2$L!$2V$^P!&&t$1_0!#BV-Q27O4i2H1ipB012Hp!#a-/BQ!$qsB!#Ay+l!tY,!#AyK!#u/X!s%%!$cN@!#:`&!#:3,S6V!#:B/!#:{6!sd0v!sd1W!sd05!#;U15Q3T!#;3H!#CDP7O6S6X!#bZJ!s/%!#;Q$6O2Q4zO3S6YO3S6ZQ!$]:m!$u4%!$T\$KO2S6[!t#&S6\!#[sh6[O3Q4qQ6Y!t$+]!#Eo/!#<1a>!yj61Af5!#:n%0Q69!$mv'Q51!%Iu%69Q5Z!$8P'3!#;X-4!$mm:!#;>H>f0Q2jQ25Q!%zg'!#zJ%!$Lz'!#MK+!s>%!%gF$!}++;f\f`!#YO;!#ziu!s%%!$_28CO2S6^Q5=!#eC'!sM16^!#e_8!~3EAf9!}>-4!~00!sU0RQ1=f9O2!sV0!s2-!$o;:!s^$8!s^=!#Fy'5vf9Q5C!#Fb_!#|nB!}n%!#|Xo!}XE!|x-!$Xx&!#|Rfi2I4__x8!s4$Ii2J4__x9!s4$JQ!yx>!#FX08O2S6_!wg$!$Xw-6NO2Q6_!#F\,!&$D&7!$Wh$!}v$1\!sh%Q1\f9f:O2!~&%6N!s;%YQ5\!$;N$!#Fs&6!~A/7O2O2!sP'1\f8!yu$6!#FpA!#F|O!s+$D!s+$I!s+$J!#G6$!~w21nO1O1!#e@1!%oz3n!#3+56f7fZf^p!#ea+?!#389!#GV1Q1nQ!#G#43!#G#-|Q3}Q2zQ1qQ2{O!&A0+!s4$S6`Q1!&;SE2|!%@w,8!%Af$O3S6!%lY$tQ2{!&67'S6b!&6:1!#_k9f1O4!&6O5S6cO2S6dO2S6eO2g01`Pg01ah!sb$Q2{fyg01c!#]X+h!#AQ'eg01d!$T5&!tS$AQ1Y!t;$g01ebS6fQ18!#`\$g!#F1%gQ62!yX$of1!#TTP!#tt4!$m_+L!$N|,!sM2!$nb-!$OK6O3S6h!#uNA6V!#US76W!#@z]!#5H@5Q!$f`L3iQ3`!#>s%65Q5GO3S6i!#@sL!%Wo_Q6iQ!$}T7!#A/Wg!#un8!va;k!v7M3j!$Ry$!v4'S6j!#tSp1AQ4~Q2Tf2Q69O2O2S6kQ4}Q!#sW$!s6$l!s3$0f6O2S6!%u3&6Lf6!|&$f6Q6M!s_%n!#6<Xf0Q!#Uq&!}0%7O2!#VF'f6!#Uw/!#t&GO2i2K2Hx!uh$K!s+$0!#PPA!#b%9lf6fTp+01a!%%;I6o!t7C!#b+=!u|&!#cC$b!$|@U6pO8O5Q2zQ6`Q6eg01fL!#7m%3DQ4MQ!%Gg&p+01f!#ZA/e!#ZA$qO4Q3OQ4MO1S6rO3S6s!#6O&p+01Yfug01gmQ!s=&p!#6W3iA!sB'O2Q6oQ6pg01jS!t?%6qQ6r!s1+!%[sC!$1x>!|O@f!#am1!|7?!v/$Yf0f0O2!zf%!%_0%O1!wF:!#HQ0!%^1F!u?3!#m>-!#cYD3r!u?H!~P%!~5'YQ3tQ3t!uJ'!}2%f0Q!%\]%O2!uSGO7O9!#W&$kgS6t!y[6gQ37O4Q6rO3f!%pS$m5!|P%!#_%+!%O83p,2HL!#<6B!#OJ5!#;7C!#U-2!#;0$f!sU95!#;f$!%:IO!#J$9!#;rV!#il'64!#il$u!#<&Zu!$3&,RO1O2O3S6v!#9%'g01nU!sr7O5!#<T~!#<T$v!#<Tsu!sr3!wZ:6jQ6X!$1Ib!s+$!#Vm65UQ6kg01o9S6wO2Q4}Q6lQ6m!s?$nf9!#jf_>f0Q5U!#Em%,1Sf7!#<X$7!&8n%g01oVS6xO!#w-$!sQ'!$|:+!sV+2V!sH2g!sH4Z!sH2j!sH4_!sH12!t45c!sj2l!sH361!sj2!#LB'!sk,k!sI$6wO2!s$/!#;['7!#>Q:!#mJGQ!#4l3!#KP&4!#5+2,1SQ6x!s>4!&;`/!sC5g!sC?!$\R&2^!sC5!&:A-!s`5!&9{&60!s`6!&9;-!#7&$!s$1f1O2eQ6tg020`p!%_H>!sP$O:!#Ag-O8Q2zQ6aQ6dQ19Q1vQ6t!#OeJhO1O8Q6gO2O1g022!$^r+jp+01k!#OI+f1fsf1f0O2O6!#C5/6ae!tN$bQ6cg023]!sW$!w{&!&,%1fmO6!#P[$g024n!t;,!t60n!t6&5!u\04!#[I&|efk!s4'!s:&2~ep+01\!s3$!&29O2}!#Ag%gO<ei2L3HFK!zG$Li2M3HIN!tL$Mi2N4HOUT!s4$N!tn%n20010!s#$12!s/&i2O1H!sK$Oi2P5Hstrm!s5$P!sZ+1!sZ3!sU'Q3HP!#4v$Q!sSER3HHD!s3$R!sSES3HPV!s3$S!sSET2HW!s2$T!sREU2HS!s2$U!sREV3Hsp!s3$V!sS?2!sS$W3Hol!sS$Wi2X3Hao!s3$X!w@=!t5'Y4Eout!s4$Y!sTEZ3Ein!s3$Z!u8E[2Lh!s2$[!sRE\2L!uc%\!sRE]2Lw!s2$]!v7E^2H!#`w$^i2_3HGR!s3$_i2`2MF!s2$`!t?Ea3HAG!s3$a!sSEb3HR!z$%b!sSEc3HR!tn%c!sSC!wcEd2Z!xe%d!sRC!s+$G!sxEe2Zs!s2$e!sREf2C!x\%f!umEg2C!x\%g!sREh2C!x\%h!x\Ei3HRL!s3$ii2j3Ha!%hG$ji2k3Ha!sy%ki2l3HS!&-,$li2m2H!y'%m!uZEn2H!#3x$!#6q%n21!sR<o2b!vZ%!wZ%Fi2p1X!s1$pi2q1!#5=$qi2r2m!tt%ro").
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



(* the front's stops *)
Definition dfCA0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x134)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x41c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x724));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x24e8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_bits; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy] [].

(* every status deflateStateCheck passes (U's DeflEarly6u.dstat_any) *)
Definition dstat_anyA (st : Z) : Prop :=
  st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.

(* deflateStateCheck's status bitmask (bit st - 57 for 57 .. 113), read-only data at deflate's second pc-relative target
   (AU: AddrAU.a_deflate_2, its .rodata datum the mask;                 the 11-15 / ASan absolute addresses dropped) *)
Lemma mask_cellA : forall m, Mem.mem_inv s6a_segs m -> cell s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_2 8 72127979962044417.
Proof using .
  intros m HI. unfold cell.
  rewrite (rdn_ext s6a_segs 8 m (fun _ => None) (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_2)); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. destruct (m x) as [b|] eqn:E; [|reflexivity].
    exfalso. pose proof (HI x b E) as Hro. change s6a_segs with DAUImg.psegs in Hro. rewrite DAUImg.p_ro_addr in Hro.
    apply Bool.andb_false_iff in Hro. destruct Hro as [H|H]; [apply Z.leb_gt in H | apply Z.ltb_ge in H]; lia.
Qed.

(* the registers at +0x134 (b4, the both image: l.99537-     ) *)
Definition FAREGS (R : bvmap 5 word) : Prop :=
  getr R 10 = zw (-2) /\ getr R 11 = zw flush /\ getr R 12 = zw strm /\ getr R 2 = zw SP
  /\ getr R 21 = zw 2147450880 /\ getr R 15 = zw ((strm + 56) / 2 ^ 3 + 2147450880) /\ getr R 13 = zw (strm + 56).

Local Ltac fa_fin HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M; exists R, M; split; [exact Hms|];
    split; [the_DI|]; split; [the_AF|];
    split; [unfold FRMSD, DEFL_FR6a; repeat split; frame_cells|];
    split; [unfold FAREGS; repeat split; reg1 HR Hfr|];
    split; [own_agree | fr_weak Hfr]
  end.

Local Ltac fa_run st dirs rds :=
  run_cfg dfCA0 ([(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 256))]) 120%nat dirs
    ([RVal (ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (EVar 37);
      RVal (ELit 0); RVal (EVar 32); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0); RVal (ELit st)] ++ rds)
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)]
    [zp_zalloc zp; zp_zfree zp].

(** * FA: entry -> +0x134 *)
Lemma fa_blkA : forall regs,
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  dstat_anyA (ds_status ds) -> 0 < S -> 0 < strm -> 0 < zp_zalloc zp < 2 ^ 64 -> 0 < zp_zfree zp < 2 ^ 64 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate) : word) mem s6a_rom)
           (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x134)) : word) M s6a_rom)
    /\ DI M M ds /\ AF M /\ FRMSD sp M regs /\ FAREGS R /\ agree_out [(SP, 256)] mem M
    /\ (forall r : reg, reg_in r [2; 10; 12; 13; 14; 15; 16; 17; 21]%bv = false -> getr R r = getr regs r).

Proof using HF HL.
  intros regs P10 P11 P2 P1 Hst HS0 Hstrm0 Hza Hzf.
  (*                helper split: statuses 42 / 57 / 69 / 73 by DflA6a_2h.fa_blkA_h *)
  destruct Hst as [E|[E|[E|[E|Hst]]]];
    [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_2h.fa_blkA_h; solve [eassumption | lia] .. | idtac ].
  (* b4, the both image: UBSan's alignment checks of strm (l.99541) and of the state (l.99574), from the kit's UBT *)
  pose proof (DeflKit6a.UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as HUB. open_ubt HUB.
  assert (US8' : S mod 2 ^ 3 = 0) by exact US8.
  assert (USTRM8' : strm mod 2 ^ 3 = 0) by exact USTRM8.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA) as HAF.
  pose proof HDI as (HB & HRZ & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & HROM & _ & MF & HGRm) & _). unfold mapped in MF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. unfold DEFL_FR6a in HFK, HKF.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & _ & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A6.
  pose proof HAF as (RTC & SSS & _ & _ & _ & _ & SST & _). pose proof (proj1 RTC) as SB.
  unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  destruct (shbase_cells s6a_segs _ SB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_1)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (mask_cellA mem (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) mem (dsh_rom _ _ _ _ _ _ _ _ _ _ _ HH))) as CM.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (ds6a_status _ _ _ _ Hsc) as C8.
  pose proof (zsl_zalloc s6a_segs _ _ _ _ _ Zs) as Z64. pose proof (zsl_zfree s6a_segs _ _ _ _ _ Zs) as Z72.
  pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as Z56.
  unfold cell in C0, C8, Z64, Z72, Z56, CM.
  assert (CM' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_2)) 8 = Some (Z_to_le_bytes 8 72127979962044417)) by exact CM.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25. pose proof (u64_range (getr regs 26)) as U26.
  pose proof (u64_range (getr regs 27)) as U27.
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 0 ltac:(lia)) as M0. unfold ZRF in M0. cbn [nth fst snd] in M0.
  unfold mapped in M0.
  destruct Hst as [E|[E|[E|E]]]; rewrite E in C8.
  - fa_run 91 [true; true; true; true; true; true; true; true; true; true; true; true; false; false] [RVal (ELit 72127979962044417)].
    fa_fin HDI HAF.
  - fa_run 103 [true; true; true; true; true; true; true; true; true; true; true; true; false; false] [RVal (ELit 72127979962044417)].
    fa_fin HDI HAF.
  - fa_run 113 [true; true; true; true; true; true; true; true; true; true; true; true; false; false] [RVal (ELit 72127979962044417)].
    fa_fin HDI HAF.
  - fa_run 666 [true; true; true; true; true; true; true; true; true; true; true; true; true; true] (@nil (option expr)).
    fa_fin HDI HAF.
Qed.

End Walk.
End FXG.
