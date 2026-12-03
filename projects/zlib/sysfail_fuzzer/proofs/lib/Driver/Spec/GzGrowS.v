(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadM GzReadFuel GzRdOpsM
     GzGetsM GzSeekM GzBufferS GzOpenM GzDopenM GzSetparamsM GzCloseRunS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPut_m GzPrintf_m GzFlushM GzqM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).

 
Definition GZ_B2 : Z := 2 * 65536.
Definition grow (b : Z) (g g' : gzst) : Prop :=
  GzBoundS.gz_lowU g -> GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + b.
Definition gz_entry (g : gzst) : Prop :=
  GzCloseRunS.gzclose_ok g
  /\ (gz_mode g = GZ_READ -> OIdef.WQ g /\ OIdef.GzUI g /\ OIdef.GzWB g).



Definition gz_fetch_grow_stmt : Prop :=
  forall g f gh a gh', gz_entry g -> gz_mode g = GZ_READ -> gz_have g = 0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzReadM.gz_fetch_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK f g gh = Prog.MRet (a, gh') ->
    grow GZ_B2 g (snd a).
Definition gz_skip_grow_stmt : Prop :=
  forall g f sf gh a gh', gz_entry g -> gz_mode g = GZ_READ -> GzBoundS.gz_bndU g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzReadM.gz_skip_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK sf f g gh = Prog.MRet (a, gh') ->
    grow GZ_B2 g (snd a).
Definition gz_read_grow_stmt : Prop :=
  forall g f fu sf len gh a gh', gz_entry g -> gz_mode g = GZ_READ -> GzBoundS.gz_bndU g -> 0 <= len <= 2 ^ 32 ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzReadM.gz_read_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK fu sf f len g gh = Prog.MRet (a, gh') ->
    grow (len + GZ_B2) g (snd a).
 
Definition gzread_grow_stmt : Prop :=
  forall g f fu sf len gh a gh', gz_entry g -> GzBoundS.gz_bndU g -> 0 <= len <= 2 ^ 32 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzReadM.gzread_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK fu sf f len g gh = Prog.MRet (a, gh') ->
    grow (len + GZ_B2) g (snd a).
 
Definition gzfread_bound (size nitems : Z) : Z :=
  if negb (size =? 0) && (2 ^ 64 <=? size * nitems) then 0 else size * nitems + GZ_B2.
Definition gzfread_grow_stmt : Prop :=
  forall g f fu sf size nitems gh a gh', gz_entry g -> GzBoundS.gz_bndU g -> 0 <= size -> 0 <= nitems ->
    (size = 0 \/ size * nitems <= 2 ^ 32 \/ 2 ^ 64 <= size * nitems) -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzfread_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK fu sf f size nitems g gh
      = Prog.MRet (a, gh') ->
    grow (gzfread_bound size nitems) g (snd a).
 
Definition gzgetc_grow_stmt : Prop :=
  forall g f fu sf gh a gh', gz_entry g -> GzBoundS.gz_bndU g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzgetc_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK fu sf f g gh = Prog.MRet (a, gh') ->
    grow (1 + GZ_B2) g (snd a).


Definition gzgetc_macro_grow_stmt : Prop :=
  forall g f fu sf gh a gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzgetc_macro_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK fu sf f g gh = Prog.MRet (a, gh') ->
    grow (1 + GZ_B2) g (snd a).
 
Definition gzungetc_grow_stmt : Prop :=
  forall g f sf c gh a gh', gz_entry g -> GzBoundS.gz_bndU g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzungetc_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK sf f c g gh = Prog.MRet (a, gh') ->
    grow GZ_B2 g (snd a).
 
Definition gzgets_grow_stmt : Prop :=
  forall g f sf len gh a gh', gz_entry g -> GzBoundS.gz_bndU g -> 0 <= len <= 2 ^ 32 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzGetsM.gzgets_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) HK sf f len g gh = Prog.MRet (a, gh') ->
    grow (len + GZ_B2) g (snd a).

 
 
Definition gzopen_new_stmt : Prop :=
  forall path mode gh g' gh', GzOpenM.gzopen_m HK path mode gh = Prog.MRet (Some g', gh') ->
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' = 0.
Definition gzdopen_new_stmt : Prop :=
  forall fd mode gh g' gh', GzDopenM.gzdopen_m HK fd mode gh = Prog.MRet (Some g', gh') ->
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' = 0.
 
Definition gzbuffer_grow_stmt : Prop :=
  forall g sz, grow 0 g (snd (GzBufferS.gzbuffer_m g sz)).
 


Definition gzsetparams_grow_stmt : Prop :=
  forall g level strategy gh a gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzSetparamsM.gzsetparams_m HK (GzErrorS.gz_error_h HK) strerr g level strategy gh = Prog.MRet (a, gh') ->
    grow 0 g (snd a).

 
Definition gzrewind_grow_stmt : Prop :=
  forall g gh a gh', gz_entry g -> GzSeekM.gzrewind_m HK g gh = Prog.MRet (a, gh') -> grow 0 g (snd a).
 
Definition gzseek_bound (g : gzst) (offset whence : Z) : Z :=
  match GzSeekM.gzseek64_plan g offset whence with
  | GzSeekM.SkRefuse => 0
  | _ => Z.abs offset + GZ_B2
  end.


Definition gzseek64_grow_stmt : Prop :=
  forall g offset whence gh a gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) ->
    - 2 ^ 63 <= offset < 2 ^ 63 ->
    GzSeekM.gzseek64_m HK g offset whence gh = Prog.MRet (a, gh') ->
    grow (gzseek_bound g offset whence) g (snd a).



 
Definition gzwrite_bound (len : Z) : Z := if 2 ^ 31 <=? len then 0 else len.
Definition gzwrite_grow_stmt : Prop :=
  forall g a src len gh r gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 <= len ->
    (len < 2 ^ 31 -> len <= GzWrite_m.zlen src /\ GzWrite_m.byte_list src) ->
    GzWrite_m.gzwrite_m HK (GzErrorS.gz_error_h HK) strerr g a src len gh = Prog.MRet (r, gh') ->
    grow (gzwrite_bound len) g (snd r).
 
Definition gzfwrite_bound (size nitems : Z) : Z :=
  if (size =? 0) || (2 ^ 64 <=? size * nitems) then 0 else size * nitems.
Definition gzfwrite_grow_stmt : Prop :=
  forall g a src size nitems gh r gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 <= size -> 0 <= nitems ->
    (size = 0 \/ 2 ^ 64 <= size * nitems \/ size * nitems < 2 ^ 31) ->
    (0 < size * nitems < 2 ^ 31 -> size * nitems <= GzWrite_m.zlen src /\ GzWrite_m.byte_list src) ->
    GzPut_m.gzfwrite_m HK g a src size nitems gh = Prog.MRet (r, gh') ->
    grow (gzfwrite_bound size nitems) g (snd r).
 
Definition gzputc_grow_stmt : Prop :=
  forall g a c gh r gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 
    GzPut_m.gzputc_m HK g a c gh = Prog.MRet (r, gh') -> grow 1 g (snd r).
 
Definition gzputs_grow_stmt : Prop :=
  forall g a str gh r gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 
    GzWrite_m.byte_list str -> GzPut_m.gzputs_m HK g a str gh = Prog.MRet (r, gh') ->
    grow (Z.of_nat (length str)) g (snd r).
 
Definition gzprintf_bound (fmt : list Z) (args : list Printf_model.parg) : Z :=
  match Printf_model2.printf_pieces2 fmt args with Some (_, r) => Z.max 0 r | None => 0 end.
Definition gzprintf_grow_stmt : Prop :=
  forall g fmt args gh r gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) ->
    SysState.sys_wf (ZHooksS.gs_sys gh) -> 
    GzPrintf_m.gzprintf_x HK g fmt args gh = Prog.MRet (r, gh') ->
    grow (gzprintf_bound fmt args) g (snd r).
 
Definition gzflush_grow_stmt : Prop :=
  forall g fl gh r gh', gz_entry g -> GzBoundS.gz_bndU g -> (gz_mode g = GZ_WRITE -> gz_have g = 0) -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 
    GzFlushM.gzflush_m HK g fl gh = Prog.MRet (r, gh') -> grow 0 g (snd r).
 
Definition gzdirect_grow_stmt : Prop :=
  forall g gh r gh', gz_entry g -> GzBoundS.gz_bndU g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> GzqM.gzdirect_hm HK g gh = Prog.MRet (r, gh') -> grow GZ_B2 g (snd r).
